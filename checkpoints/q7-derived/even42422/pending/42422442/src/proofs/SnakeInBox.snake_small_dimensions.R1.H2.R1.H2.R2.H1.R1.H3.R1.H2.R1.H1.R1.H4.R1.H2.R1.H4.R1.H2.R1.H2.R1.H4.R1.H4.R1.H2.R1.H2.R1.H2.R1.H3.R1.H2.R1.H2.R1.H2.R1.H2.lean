import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s30184 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359035) (lf 57349) (lf 57349)) (node (lf 352291) (lf 1080959577745129518) (lf 352291) (lf 352291)) (node (lf 4228243487) (lf 1062934733338279944) (lf 4228243487) (lf 4228243487)) (node (lf 1925283) (lf 90169349013516) (lf 1925283) (lf 1925283))) (node (node (lf 9740205143286557491204) (lf 3195253) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15772000427) (lf 7084261378811794538524) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147973) (lf 1130504671472320532) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449960523) (lf 135252279214136) (lf 7449960523) (lf 7449960523))) (node (node (lf 10671497359) (lf 878297595452440606) (lf 10671497359) (lf 10671497359)) (node (lf 16174686381) (lf 7822203208151649861676) (lf 16174686381) (lf 16174686381)) (node (lf 16175079569) (lf 828752501791981604) (lf 16175079569) (lf 16175079569)) (lf 16577880275)) (node (node (lf 87421443301523) (lf 13087719478) (lf 87421443301523) (lf 87421443301523)) (node (lf 106115288719541) (lf 123157382692916) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810587) (lf 1062957274601717828) (lf 1810587) (lf 1810587)) (lf 3260675))) (node (node (node (lf 1335443) (lf 3162439) (lf 1335443) (lf 1335443)) (node (lf 99517413499013) (lf 14228258900) (lf 99517413499013) (lf 99517413499013)) (node (lf 11806492703664571351088) (lf 1130493675819008012) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 15638241477) (lf 129752305074196) (lf 15638241477) (lf 15638241477))) (node (node (lf 1006739467) (lf 3539327) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577765) (lf 8855247889082935050268) (lf 130304007577765) (lf 130304007577765)) (node (lf 15638012041) (lf 747682760361295894) (lf 15638012041) (lf 15638012041)) (node (lf 1080994218402152652) (lf 140753058660456) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 11879456905) (lf 810742495423397932) (lf 11879456905) (lf 11879456905)) (node (lf 16308953267) (lf 7896071249239915102252) (lf 16308953267) (lf 16308953267)) (node (lf 14832804037) (lf 1130504672680280102) (lf 14832804037) (lf 14832804037)) (lf 13798700558169410289718)) (node (node (lf 7895918115861830975622) (lf 13691543628) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526425) (lf 123157516910646) (lf 12953526425) (lf 12953526425)) (node (lf 6241755165) (lf 1098987171132375110) (lf 6241755165) (lf 6241755165)) (lf 3244303))) (node (node (node (lf 11074084997) (lf 3359067) (lf 11074084997) (lf 11074084997)) (node (lf 127005875364007) (lf 94568200896536) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613893) (lf 698139315632504846) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 130851950936086) (lf 7449927719) (lf 7449927719))) (node (node (lf 86321394720907) (lf 1179683) (lf 86321394720907) (lf 86321394720907)) (node (lf 61026049777679) (lf 8855401011470265925660) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906480325) (lf 1153059503383511062) (lf 15906480325) (lf 15906480325)) (node (lf 16040911023) (lf 9445615772429915291704) (lf 16040911023) (lf 16040911023))) (node (node (lf 46732801187861) (lf 900815587817930787) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424759972) (lf 7896017207143898185774) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967038151) (lf 1130504673351368752) (lf 14967038151) (lf 14967038151)) (lf 17248985321)) (node (node (lf 10268876937) (lf 864774701003046936) (lf 10268876937) (lf 10268876937)) (node (lf 2056381) (lf 123158724870216) (lf 2056381) (lf 2056381)) (node (lf 14967038111) (lf 1130537662727225452) (lf 14967038111) (lf 14967038111)) (lf 3440927))) (node (node (node (lf 2617434119) (lf 3211625) (lf 2617434119) (lf 2617434119)) (node (lf 15637880997) (lf 8855301930079440338968) (lf 15637880997) (lf 15637880997)) (node (lf 98531217821732469624815622) (lf 1130531059349127182) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282160193960349040712) (lf 135251071254566) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7526974222789667537028) (lf 10201096216) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 62125695688749) (lf 8855256897381701435422) (lf 62125695688749) (lf 62125695688749)) (node (lf 1071978770662473870) (lf 15570526312) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 17248952559)) (node (node (lf 117110136348821) (lf 878301994975412276) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107859607) (lf 116559910174766) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101239449) (lf 882806692436803640) (lf 15101239449) (lf 15101239449)) (lf 1720445433782452286)) (node (node (lf 846763051944411276) (lf 918821195066474526) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094074925) (lf 1130485978969063432) (lf 4094074925) (lf 4094074925)) (node (lf 876647) (lf 96766150443016) (lf 876647) (lf 876647)) (lf 3391789)))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (node (lf 1400995) (lf 864791193677463606) (lf 1400995) (lf 1400995)) (node (lf 12953575599) (lf 1098963530357309448) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 135249326424076) (lf 1876069) (lf 1876069))) (node (node (lf 1188989885655097348) (lf 3252619) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 8633859947400709554314) (lf 6641602571436743295004) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13490512009) (lf 1130512368053829652) (lf 13490512009) (lf 13490512009)) (node (lf 1941613) (lf 129755526299716) (lf 1941613) (lf 1941613))) (node (node (lf 96217938911367) (lf 864777994370547742) (lf 96217938911367) (lf 96217938911367)) (node (lf 12953460881) (lf 6715425585324827770924) (lf 12953460881) (lf 12953460881)) (node (lf 14295916691) (lf 891802896575283236) (lf 14295916691) (lf 14295916691)) (lf 1675403390463279156)) (node (node (lf 100615985504407) (lf 12885426211) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953526455) (lf 7822284278442500816950) (lf 12953526455) (lf 12953526455)) (node (lf 1728715) (lf 1098986071620747332) (lf 1728715) (lf 1728715)) (lf 3449251))) (node (node (node (lf 872488965) (lf 3342663) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 6420169582758764707864) (lf 1368103) (lf 1368103)) (node (lf 1153027620231151800) (lf 828747552983023628) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676901) (lf 9445525680646158417940) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624254603) (lf 89620667826204) (lf 13624254603) (lf 13624254603)) (node (lf 6936768500368374268044) (lf 7896026204447548293148) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1679563) (lf 1130504671606538262) (lf 1679563) (lf 1679563)) (node (lf 1067481769849749676) (lf 135256305746036) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14161191059) (lf 900827139401121836) (lf 14161191059) (lf 14161191059)) (node (lf 33538930286629) (lf 8855337969871575646252) (lf 33538930286629) (lf 33538930286629)) (node (lf 16443416725) (lf 1130512369261789222) (lf 16443416725) (lf 16443416725)) (lf 16577781943)) (node (node (lf 7896026205551422750854) (lf 14227767363) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516157) (lf 7822338327135587500096) (lf 516157) (lf 516157)) (node (lf 14832803997) (lf 1153030366660919366) (lf 14832803997) (lf 14832803997)) (lf 3277079))) (node (node (node (lf 13221601413) (lf 3539291) (lf 13221601413) (lf 13221601413)) (node (lf 11208532105) (lf 6715425574329711493144) (lf 11208532105) (lf 11208532105)) (node (lf 97926681079912863791333380) (lf 16845488142) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040927463) (lf 6494001593950499291158) (lf 16040927463) (lf 16040927463))) (node (node (lf 112710479093899) (lf 734172511369134104) (lf 112710479093899) (lf 112710479093899)) (node (lf 97318524477583) (lf 6715389548831227346974) (lf 97318524477583) (lf 97318524477583)) (node (lf 130305886822541) (lf 16845684774) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856946225) (lf 9445795942803289505896) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 99516071190675) (lf 918829986595848227) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424645268) (lf 7527091332868290822190) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 118211661586583) (lf 1130512369932877872) (lf 118211661586583) (lf 118211661586583)) (lf 2007225)) (node (node (lf 1269787) (lf 783712106733486108) (lf 1269787) (lf 1269787)) (node (lf 2056383) (lf 131955086458956) (lf 2056383) (lf 2056383)) (node (lf 193520556818524) (lf 1130537662861443182) (lf 193520556818524) (lf 193520556818524)) (lf 3195173))) (node (node (node (lf 10134560903) (lf 3342697) (lf 10134560903) (lf 10134560903)) (node (lf 15637815433) (lf 8855337958876459368472) (lf 15637815433) (lf 15637815433)) (node (lf 14430036103) (lf 1098963530759962638) (lf 14430036103) (lf 14430036103)) (node (lf 1621357445551800392) (lf 108863462883376) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 7527046286980976582788) (lf 783715955829489692) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11879702701) (lf 8855301933377975222302) (lf 11879702701) (lf 11879702701)) (node (lf 1679505) (lf 15973179502) (lf 1679505) (lf 1679505)) (lf 17248952557)) (node (node (lf 7822230220957885309074) (lf 954862087988478004) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9076653869361651925142) (lf 7896026217641687826484) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843353) (lf 1130531062167699512) (lf 1843353) (lf 1843353)) (lf 8657969217)) (node (node (lf 8117414155484147122316) (lf 864785696119324716) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559213) (lf 1130493675550572552) (lf 12953559213) (lf 12953559213)) (node (lf 106994141370981130044981282) (lf 127552476479496) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178801)))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 1597573) (lf 1597573)) (node (lf 10773348927599370608674) (lf 900825488254632000) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12819226783) (lf 1153006725885853704) (lf 12819226783) (lf 12819226783)) (node (lf 7047258149) (lf 140747018862606) (lf 7047258149) (lf 7047258149))) (node (node (lf 9731907717) (lf 3219847) (lf 9731907717) (lf 9731907717)) (node (lf 26941055082509) (lf 8855211860285916020764) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646789) (lf 1071941933398343700) (lf 1646789) (lf 1646789)) (node (lf 13429734148749317144620) (lf 127556637229126) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 79724190736521) (lf 10940039198) (lf 79724190736521) (lf 79724190736521)) (node (lf 8855301943827497320592) (lf 98967589650476) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1744981) (lf 1062939682415673380) (lf 1744981) (lf 1744981)) (lf 16443662517)) (node (node (lf 100615985488019) (lf 918844288233209928) (lf 100615985488019) (lf 100615985488019)) (node (lf 1515703) (lf 8855337975369133785142) (lf 1515703) (lf 1515703)) (node (lf 1663131) (lf 1153029267149291588) (lf 1663131) (lf 1663131)) (lf 3227913))) (node (node (node (lf 1409392645) (lf 3375445) (lf 1409392645) (lf 1409392645)) (node (lf 10847144912192639614982) (lf 6420178589958019465240) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 565315) (lf 1130531059214909452) (lf 565315) (lf 565315)) (node (lf 9003074085041038983332) (lf 90170020102166) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 24740957888523) (lf 98966986424372) (lf 24740957888523) (lf 24740957888523)) (node (lf 8707709974640019669132) (lf 7896071240443822080028) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679437) (lf 1130512368188047382) (lf 1679437) (lf 1679437)) (node (lf 7449927727) (lf 6789194543922755797030) (lf 7449927727) (lf 7449927727))) (node (node (lf 15944596496403) (lf 1080971124496269356) (lf 15944596496403) (lf 15944596496403)) (node (lf 64324987297813) (lf 7896161321232462676012) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 1130533259983028262) (lf 1761367) (lf 1761367)) (lf 16577896681)) (node (node (lf 31337759301641) (lf 15033720928) (lf 31337759301641) (lf 31337759301641)) (node (lf 516139) (lf 8855392024062220468288) (lf 516139) (lf 516139)) (node (lf 794719) (lf 1071984265065775208) (lf 794719) (lf 794719)) (lf 3375389))) (node (node (node (lf 1105927) (lf 3440993) (lf 1105927) (lf 1105927)) (node (lf 15637815463) (lf 98966247473176) (lf 15637815463) (lf 15637815463)) (node (lf 8412670172896167502018) (lf 792718756098211854) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577847527) (lf 9445525681745670045718) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293082253) (lf 810737553325326360) (lf 95118293082253) (lf 95118293082253)) (node (lf 7010555477762724118670) (lf 6715398556030482104350) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1663119) (lf 12349300792) (lf 1663119) (lf 1663119)) (lf 62129722695729)) (node (node (lf 117110136283283) (lf 963877534318641198) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424767508519) (lf 7822284274044454305838) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101255893) (lf 1130533260654116912) (lf 15101255893) (lf 15101255893)) (lf 1908921)) (node (node (lf 1302683) (lf 918820095554846748) (lf 1302683) (lf 1302683)) (node (lf 1400987) (lf 123159664394326) (lf 1400987) (lf 1400987)) (node (lf 193522637217884) (lf 1130538762775740532) (lf 193522637217884) (lf 193522637217884)) (lf 3326245))) (node (node (node (lf 11208351879) (lf 3162479) (lf 11208351879) (lf 11208351879)) (node (lf 1044931881714614408) (lf 112160387203096) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 57729259987013) (lf 1130485979774369812) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175145189) (lf 134152230699056) (lf 16175145189) (lf 16175145189))) (node (node (lf 1215997189164187654) (lf 819740898585133084) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 12953460911) (lf 112160789856286) (lf 12953460911) (lf 12953460911)) (node (lf 1974497) (lf 16510050422) (lf 1974497) (lf 1974497)) (lf 16175145137)) (node (node (lf 1237015) (lf 864791194952532022) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 7896071253637961613364) (lf 1515577) (lf 1515577)) (node (lf 761939) (lf 1098979474550980664) (lf 761939) (lf 761939)) (lf 17248821441)) (node (node (lf 86441664369572064459407374) (lf 963864887921655852) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12684992669) (lf 828747552714588168) (lf 12684992669) (lf 12684992669)) (node (lf 1876163) (lf 135249057988616) (lf 1876163) (lf 1876163)) (lf 3277107)))) (node (node (node (node (lf 1597575) (lf 3195205) (lf 1597575) (lf 1597575)) (node (lf 11611185285) (lf 12886081600) (lf 11611185285) (lf 11611185285)) (node (lf 96718788228421268288241712) (lf 698140415009931276) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7852564517) (lf 101165002326036) (lf 7852564517) (lf 7852564517))) (node (node (lf 13490069641) (lf 3408255) (lf 13490069641) (lf 13490069641)) (node (lf 90671650296583557193433100) (lf 7822203199355556839452) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13490495625) (lf 1130538756333289492) (lf 13490495625) (lf 13490495625)) (node (lf 132507057873069) (lf 140750776959046) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11879456911) (lf 783720904101576748) (lf 11879456911) (lf 11879456911)) (node (lf 12282405043) (lf 7896026213243641315372) (lf 12282405043) (lf 12282405043)) (node (lf 12544308438262509879316) (lf 1130537657895387172) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2023543)) (node (node (lf 118208171532423) (lf 13423370312) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953526453) (lf 112162400469046) (lf 12953526453) (lf 12953526453)) (node (lf 6510321741) (lf 1062958374113345606) (lf 6510321741) (lf 6510321741)) (lf 3195149))) (node (node (node (lf 4630683653) (lf 3408215) (lf 4630683653) (lf 4630683653)) (node (lf 12282290311) (lf 7084324427007554584600) (lf 12282290311) (lf 12282290311)) (node (lf 1614019) (lf 1130534357749841932) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 107762206408726) (lf 7047274567) (lf 7047274567))) (node (node (lf 42334217674757) (lf 109962102702152) (lf 42334217674757) (lf 42334217674757)) (node (lf 61026184060967) (lf 7896125283639350624284) (lf 61026184060967) (lf 61026184060967)) (node (lf 12249124504285601103884) (lf 1071941933532561430) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16175194343) (lf 9445561724836340236336) (lf 16175194343) (lf 16175194343))) (node (node (lf 46731190542357) (lf 13087637548) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025317) (lf 123156845821996) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104422856248672278) (lf 1130538757541249062) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2105591)) (node (node (lf 84122774184073) (lf 16107044931) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564861) (lf 123158187999296) (lf 1564861) (lf 1564861)) (node (lf 778271) (lf 1130538761970434152) (lf 778271) (lf 778271)) (lf 3490077))) (node (node (node (lf 4764803079) (lf 3539297) (lf 4764803079) (lf 4764803079)) (node (lf 12416589989) (lf 100065759117336) (lf 12416589989) (lf 12416589989)) (node (lf 8412670172895966150788) (lf 1130511268139532302) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781927) (lf 135250937036836) (lf 16577781927) (lf 16577781927))) (node (node (lf 112710479093893) (lf 900827138058944536) (lf 112710479093893) (lf 112710479093893)) (node (lf 8781505959783715618958) (lf 8855247890182446678046) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1958111) (lf 16845930564) (lf 1958111) (lf 1958111)) (lf 132507192107241)) (node (node (lf 99516071190661) (lf 11678277678) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424633159703) (lf 109962840309806) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101255833) (lf 1130537658700693552) (lf 15101255833) (lf 15101255833)) (lf 8658018415)) (node (node (lf 10478164980977407000588) (lf 10470162460) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1548349) (lf 698136016694919176) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 6124994647185017716744) (lf 843877) (lf 843877)) (lf 3260711))) (node (node (node (lf 13356032135) (lf 3375473) (lf 13356032135) (lf 13356032135)) (node (lf 1400875) (lf 131951596797976) (lf 1400875) (lf 1400875)) (node (lf 1477237857281687620) (lf 1130493676355878932) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 1974505) (lf 108863999754296) (lf 1974505) (lf 1974505))) (node (node (lf 87420906365063) (lf 954870333855924252) (lf 87420906365063) (lf 87420906365063)) (node (lf 132504104607919) (lf 131951999451166) (lf 132504104607919) (lf 132504104607919)) (node (lf 16175079629) (lf 747687708499165220) (lf 16175079629) (lf 16175079629)) (lf 7986913395)) (node (node (lf 30238650327059) (lf 954863182198366262) (lf 30238650327059) (lf 30238650327059)) (node (lf 35737953542169) (lf 8855355988668131672116) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827037) (lf 891820488761327684) (lf 1827037) (lf 1827037)) (lf 3187075)) (node (node (lf 999903581552459918) (lf 864786795630952494) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362592287) (lf 891797947497889800) (lf 4362592287) (lf 4362592287)) (node (lf 1892547) (lf 8560181037701221892104) (lf 1892547) (lf 1892547)) (lf 3178809))))) (node (node (node (node (node (lf 90117) (lf 3391803) (lf 90117) (lf 90117)) (node (lf 417827) (lf 11678122030) (lf 417827) (lf 417827)) (node (lf 516143) (lf 1130533257969762312) (lf 516143) (lf 516143)) (node (lf 1990851) (lf 96766418878476) (lf 1990851) (lf 1990851))) (node (node (lf 1188989884648439812) (lf 3277173) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11745452171) (lf 7526983236581629083676) (lf 11745452171) (lf 11745452171)) (node (lf 110514274869385) (lf 882790749048438804) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040960235) (lf 140749837434936) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745239183) (lf 878300893987373086) (lf 11745239183) (lf 11745239183)) (node (lf 106114751766673) (lf 7895990184446622285868) (lf 106114751766673) (lf 106114751766673)) (node (lf 1080987069563076752) (lf 1130504672546062372) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 16309182643)) (node (node (lf 100615582834835) (lf 900827140743299136) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416639157) (lf 131953475846196) (lf 12416639157) (lf 12416639157)) (node (lf 1827019) (lf 1130533261996294212) (lf 1827019) (lf 1827019)) (lf 3293443))) (node (node (node (lf 1597587) (lf 3211591) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 14362476630) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197744825) (lf 747682759690207244) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638241445) (lf 134150351650836) (lf 15638241445) (lf 15638241445))) (node (node (lf 5033287691) (lf 107214463729699) (lf 5033287691) (lf 5033287691)) (node (lf 103915460010125) (lf 98966515908636) (lf 103915460010125) (lf 103915460010125)) (node (lf 7181279307) (lf 1130494776001740822) (lf 7181279307) (lf 7181279307)) (node (lf 1080994218402152620) (lf 135255768875116) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 792713258540826760) (lf 819749701120606252) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 16308920467) (lf 8855301941074556616748) (lf 16308920467) (lf 16308920467)) (node (lf 14832803989) (lf 882796796832153638) (lf 14832803989) (lf 14832803989)) (lf 16577880279)) (node (node (lf 7896026205551489900690) (lf 13690830915) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1581241) (lf 131953610063926) (lf 1581241) (lf 1581241)) (node (lf 15101305045) (lf 1130537660177088582) (lf 15101305045) (lf 15101305045)) (lf 3326223))) (node (node (node (lf 13221568645) (lf 3391835) (lf 13221568645) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 7527055291976643887128) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 46734412161093) (lf 698140415144149006) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798663) (lf 134150485868566) (lf 7986798663) (lf 7986798663))) (node (node (lf 95117487743115) (lf 1335440) (lf 95117487743115) (lf 95117487743115)) (node (lf 91277957943850287122169894) (lf 117658213859356) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13758931085) (lf 11007123492) (lf 13758931085) (lf 13758931085)) (node (lf 1080995317913796782) (lf 8560181070686570725444) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 83417800140907063963435012) (lf 900815593925050414) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002857885867424759956) (lf 98967723868206) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16577650887) (lf 882802294390292528) (lf 16577650887) (lf 16577650887)) (lf 2105589)) (node (node (lf 12416393365) (lf 10201727000) (lf 12416393365) (lf 12416393365)) (node (lf 1564851) (lf 116561923440716) (lf 1564851) (lf 1564851)) (node (lf 1826975) (lf 1153051255569743899) (lf 1826975) (lf 1826975)) (lf 3490079))) (node (node (node (lf 4764917767) (lf 3228009) (lf 4764917767) (lf 4764917767)) (node (lf 15637717129) (lf 105563317338136) (lf 15637717129) (lf 15637717129)) (node (lf 12027736550504384708614) (lf 1062934733740933134) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1621357445551800420) (lf 140748629475366) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 7527046280383705464964) (lf 13087473688) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62126769446959) (lf 100066161770526) (lf 62126769446959) (lf 62126769446959)) (node (lf 1679561) (lf 16846225512) (lf 1679561) (lf 1679561)) (lf 16175194289)) (node (node (lf 117110136283269) (lf 864790095440904244) (lf 117110136283269) (lf 117110136283269)) (node (lf 135801968320663) (lf 117659421818926) (lf 135801968320663) (lf 135801968320663)) (node (lf 1745097) (lf 1130511270958104632) (lf 1745097) (lf 1745097)) (lf 1720439936224313406)) (node (node (lf 990878240020267148) (lf 10604380190) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094074909) (lf 10402988040) (lf 4094074909) (lf 4094074909)) (node (lf 942183) (lf 101164197019656) (lf 942183) (lf 942183)) (lf 3457325)))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 1138821) (lf 1138821)) (node (lf 1466531) (lf 918834389206007862) (lf 1466531) (lf 1466531)) (node (lf 12953575583) (lf 1130537656016338952) (lf 12953575583) (lf 12953575583)) (node (lf 7315726437) (lf 140746884644876) (lf 7315726437) (lf 7315726437))) (node (node (lf 9731907719) (lf 3342711) (lf 9731907719) (lf 9731907719)) (node (lf 1417261) (lf 6715389547731715719196) (lf 1417261) (lf 1417261)) (node (lf 15638012103) (lf 1044920335634071572) (lf 15638012103) (lf 15638012103)) (node (lf 59930564993069) (lf 130855037943876) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 10671480967) (lf 954849988058832926) (lf 10671480967) (lf 10671480967)) (node (lf 16174817457) (lf 7527082324569524437036) (lf 16174817457) (lf 16174817457)) (node (lf 16309215443) (lf 1130512369127571492) (lf 16309215443) (lf 16309215443)) (lf 1675403390463148084)) (node (node (lf 118208171548823) (lf 12886237248) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115288719513) (lf 7896071254737473241142) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056403) (lf 1130537660042870852) (lf 2056403) (lf 2056403)) (lf 3547567))) (node (node (node (lf 1409359877) (lf 3457353) (lf 1409359877) (lf 1409359877)) (node (lf 10846928735012479320070) (lf 7379400274593406222360) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1153027620231151792) (lf 882790748511567884) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16443547845) (lf 9445615752638705991700) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476787339) (lf 107212853870620) (lf 11476787339) (lf 11476787339)) (node (lf 8707709976289488486564) (lf 100066027552796) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13758980235) (lf 882790749182656534) (lf 13758980235) (lf 13758980235)) (node (lf 1080994217999302828) (lf 140753863966836) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 14161207443) (lf 918828892922937388) (lf 14161207443) (lf 14161207443)) (node (lf 31339638464533) (lf 109962706092076) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007206597) (lf 1044926383417786406) (lf 134705007206597) (lf 134705007206597)) (lf 16577650871)) (node (node (lf 1253401) (lf 14228676692) (lf 1253401) (lf 1253401)) (node (lf 499763) (lf 7896125303430559924288) (lf 499763) (lf 499763)) (node (lf 14832738461) (lf 1153059506604736582) (lf 14832738461) (lf 14832738461)) (lf 3326231))) (node (node (node (lf 11074183301) (lf 3318163) (lf 11074183301) (lf 11074183301)) (node (lf 15637733541) (lf 7084360455804573614104) (lf 15637733541) (lf 15637733541)) (node (lf 97926681115941660810297348) (lf 738675560569667598) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577798375) (lf 7305658333195195957270) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552835723) (lf 774708756306296856) (lf 112711552835723) (lf 112711552835723)) (node (lf 131403519221927) (lf 7084324430306089467934) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854107422429315212) (lf 11811553307) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 70926084202601)) (node (node (lf 117108257235091) (lf 918829992434565166) (lf 117108257235091) (lf 117108257235091)) (node (lf 1499191) (lf 7822239238048180518958) (lf 1499191) (lf 1499191)) (node (lf 135804116164759) (lf 1044931880975925296) (lf 135804116164759) (lf 135804116164759)) (lf 2105577)) (node (node (lf 237595) (lf 810733704497758236) (lf 237595) (lf 237595)) (node (lf 1466539) (lf 117661971955796) (lf 1466539) (lf 1466539)) (node (lf 1585337444088922204) (lf 1130538762373087342) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3227941))) (node (node (node (lf 11208302727) (lf 3195245) (lf 11208302727) (lf 11208302727)) (node (lf 15637880969) (lf 7822338305145354944536) (lf 15637880969) (lf 15637880969)) (node (lf 127008023044231) (lf 1130537656418992142) (lf 127008023044231) (lf 127008023044231)) (node (lf 1621357445551784008) (lf 127555160834096) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 1171471) (lf 878297595318222876) (lf 1171471) (lf 1171471)) (node (lf 106114751783085) (lf 105563719991326) (lf 106114751783085) (lf 106114751783085)) (node (lf 1843401) (lf 16846274670) (lf 1843401) (lf 1843401)) (lf 141303419347121)) (node (node (lf 7822230218758660702340) (lf 12080930868) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076626847213796245654) (lf 8855256909476329340980) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1646745) (lf 1130533261190987832) (lf 1646745) (lf 1646745)) (lf 8657838145)) (node (node (lf 1302559) (lf 900814493138354220) (lf 1302559) (lf 1302559)) (node (lf 12953559197) (lf 747682759421771784) (lf 12953559197) (lf 12953559197)) (node (lf 1892581) (lf 129751499767816) (lf 1892581) (lf 1892581)) (lf 3211569)))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 1138823) (lf 1138823)) (node (lf 10773348923200854310916) (lf 918839886764146752) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1581121) (lf 698136016963354636) (lf 1581121) (lf 1581121)) (node (lf 7315693637) (lf 82473304375316) (lf 7315693637) (lf 7315693637))) (node (node (lf 10268778629) (lf 3416479) (lf 10268778629) (lf 10268778629)) (node (lf 59926672416805) (lf 94568469331996) (lf 59926672416805) (lf 59926672416805)) (node (lf 15638012101) (lf 1130534358286712852) (lf 15638012101) (lf 15638012101)) (node (lf 110016382146554406048989228) (lf 129755660517446) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 97316511015053) (lf 10603749406) (lf 97316511015053) (lf 97316511015053)) (node (lf 1466419) (lf 7084369473998944649260) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 1130533259848810532) (lf 64327135043605) (lf 64327135043605)) (lf 16443547829)) (node (node (lf 118208171532435) (lf 963880284506996808) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416639129) (lf 109963377180726) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956932425629850) (lf 1153059506470518852) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3260681))) (node (node (node (lf 2483134469) (lf 3391829) (lf 2483134469) (lf 2483134469)) (node (lf 12282355879) (lf 6641539518842936737816) (lf 12282355879) (lf 12282355879)) (node (lf 581699) (lf 1062934733606715404) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 91269531746326) (lf 1892455) (lf 1892455))) (node (node (lf 42333143932939) (lf 100066498052150) (lf 42333143932939) (lf 42333143932939)) (node (lf 8707709976289488437388) (lf 105563585773596) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 42336231399437) (lf 1044920335768289302) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503521126143666995246) (lf 9076590809066900946982) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 29139004465171) (lf 11543085091) (lf 29139004465171) (lf 29139004465171)) (node (lf 99517816152213) (lf 8855392013067104190508) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426780905495) (lf 1071947981182058534) (lf 65426780905495) (lf 65426780905495)) (lf 2023669)) (node (node (lf 31337759285257) (lf 15033172035) (lf 31337759285257) (lf 31337759285257)) (node (lf 516123) (lf 116561118134336) (lf 516123) (lf 516123)) (node (lf 6510338079) (lf 1130534363923857512) (lf 6510338079) (lf 6510338079)) (lf 3391773))) (node (node (node (lf 1006706695) (lf 3473761) (lf 1006706695) (lf 1006706695)) (node (lf 12416508041) (lf 7084369463003828371480) (lf 12416508041) (lf 12416508041)) (node (lf 7822338331541218279556) (lf 1130500273023090702) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911047) (lf 96768029491236) (lf 16040911047) (lf 16040911047))) (node (node (lf 112710479126669) (lf 819744752580083736) (lf 112710479126669) (lf 112710479126669)) (node (lf 8781505959783715651750) (lf 95668115193886) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1827015) (lf 16845832248) (lf 1827015) (lf 1827015)) (lf 70926084186161)) (node (node (lf 86321931657349) (lf 1080959579020197934) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424767508503) (lf 7896071250339426730030) (lf 65424767508503) (lf 65424767508503)) (node (lf 14430150857) (lf 1071953478740197424) (lf 14430150857) (lf 14430150857)) (lf 1153056760913526968)) (node (node (lf 1269907) (lf 954848892573876252) (lf 1269907) (lf 1269907)) (node (lf 2056363) (lf 131955757547606) (lf 2056363) (lf 2056363)) (node (lf 1843423) (lf 1153059509825962102) (lf 1843423) (lf 1843423)) (lf 3162407))) (node (node (node (lf 13355835527) (lf 3285391) (lf 13355835527) (lf 13355835527)) (node (lf 1044936279761125512) (lf 116558433779736) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 40136939708425) (lf 10403086356) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175145189) (lf 135251742343216) (lf 16175145189) (lf 16175145189))) (node (node (lf 87420906365067) (lf 878301993364799516) (lf 87420906365067) (lf 87420906365067)) (node (lf 11879702673) (lf 116558836432926) (lf 11879702673) (lf 11879702673)) (node (lf 1843345) (lf 16846340214) (lf 1843345) (lf 1843345)) (lf 17248952497)) (node (node (lf 30238650343447) (lf 864791188510081078) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737953558581) (lf 8855301945472603127860) (lf 35737953558581) (lf 35737953558581)) (node (lf 761931) (lf 1130537659237564472) (lf 761931) (lf 761931)) (lf 141303419248833)) (node (node (lf 855771350710796430) (lf 1080958478233501740) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564735) (lf 1130504670667014152) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 140746616209416) (lf 1876131) (lf 1876131)) (lf 3359031)))) (node (node (node (node (lf 1204363) (lf 3227973) (lf 1204363) (lf 1204363)) (node (lf 15369347237) (lf 13422952520) (lf 15369347237) (lf 15369347237)) (node (lf 11806492703664705601592) (lf 10403020812) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6778560549) (lf 107762072190996) (lf 6778560549) (lf 6778560549))) (node (node (lf 13490135177) (lf 3441023) (lf 13490135177) (lf 13490135177)) (node (lf 90673421238059478307651596) (lf 7895990175650529263644) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128106595131529) (lf 10403102742) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307900154029) (lf 129757942218856) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 97316510998665) (lf 783720897659125804) (lf 97316510998665) (lf 97316510998665)) (node (lf 12148170899) (lf 100067101294636) (lf 12148170899) (lf 12148170899)) (node (lf 14295916741) (lf 1153011674963247140) (lf 14295916741) (lf 14295916741)) (lf 7986896983)) (node (node (lf 118209782210711) (lf 954875276826345539) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416622745) (lf 7896161326730020814902) (lf 12416622745) (lf 12416622745)) (node (lf 6510321693) (lf 1130533262130511942) (lf 6510321693) (lf 6510321693)) (lf 3244301))) (node (node (node (lf 4630814725) (lf 3424599) (lf 4630814725) (lf 4630814725)) (node (lf 15503646887) (lf 7379472332187444281368) (lf 15503646887) (lf 15503646887)) (node (lf 1630403) (lf 1098963530625744908) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 108861718052886) (lf 7047274535) (lf 7047274535))) (node (node (lf 42334217805837) (lf 109964250185800) (lf 42334217805837) (lf 42334217805837)) (node (lf 61026184060943) (lf 112160655638556) (lf 61026184060943) (lf 61026184060943)) (node (lf 13758980293) (lf 1130534358420930582) (lf 13758980293) (lf 13758980293)) (node (lf 132507192058031) (lf 9445831940813982957616) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46732801155093) (lf 819750800632234030) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915996881045) (lf 131952938975276) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038389123694614) (lf 1153012774474874918) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 17249001657)) (node (node (lf 10268893333) (lf 16107724912) (lf 10268893333) (lf 10268893333)) (node (lf 1548467) (lf 131954281152576) (lf 1548467) (lf 1548467)) (node (lf 1843423) (lf 1071986464089030764) (lf 1843423) (lf 1843423)) (lf 3522845))) (node (node (node (lf 1543626759) (lf 3162467) (lf 1543626759) (lf 1543626759)) (node (lf 11879620745) (lf 7379562404179991855128) (lf 11879620745) (lf 11879620745)) (node (lf 1630279) (lf 891797947900542990) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 140748495257636) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552835717) (lf 954852741401444376) (lf 112711552835717) (lf 112711552835717)) (node (lf 8781505959233624260750) (lf 98966650126366) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1826959) (lf 13288128539) (lf 1826959) (lf 1826959)) (lf 141303419363565)) (node (node (lf 117110136316053) (lf 11677491246) (lf 117110136316053) (lf 117110136316053)) (node (lf 93694038668630720082395158) (lf 8855355985369596788782) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1761481) (lf 1107982275759226928) (lf 1761481) (lf 1761481)) (lf 1720445434319454302)) (node (node (lf 10478164998020038606868) (lf 774706006990356510) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575925) (lf 1130481580922486792) (lf 4362575925) (lf 4362575925)) (node (lf 876645) (lf 7305586267904576503816) (lf 876645) (lf 876645)) (lf 3309863))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3154485291) (lf 6346391615862070296604) (lf 3154485291) (lf 3154485291)) (node (lf 1477220814650114056) (lf 747682760227078164) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16175145161) (lf 127555697705016) (lf 16175145161) (lf 16175145161))) (node (node (lf 96216999387271) (lf 10940022812) (lf 96216999387271) (lf 96216999387271)) (node (lf 132503030849681) (lf 6641611587432091074604) (lf 132503030849681) (lf 132503030849681)) (node (lf 15101173905) (lf 1130494776941264932) (lf 15101173905) (lf 15101173905)) (lf 13651122103080490516530)) (node (node (lf 47830836371475) (lf 963877534855512118) (lf 47830836371475) (lf 47830836371475)) (node (lf 1405154423445291032) (lf 112162266251316) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1810643) (lf 1130512371275055172) (lf 1810643) (lf 1810643)) (lf 3195139)) (node (node (lf 8191210140077751713934) (lf 900815592649981998) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 532543) (lf 1130512367248523272) (lf 532543) (lf 532543)) (node (lf 1892515) (lf 9445795890026731372552) (lf 1892515) (lf 1892515)) (lf 3211577))))) (node (node (node (node (node (lf 155653) (lf 3506491) (lf 155653) (lf 155653)) (node (lf 1351843) (lf 954862086713409588) (lf 1351843) (lf 1351843)) (node (lf 516127) (lf 1071941932593037320) (lf 516127) (lf 516127)) (node (lf 1990819) (lf 101164465455116) (lf 1990819) (lf 1990819))) (node (node (lf 9740205143286557491204) (lf 3309941) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15772016811) (lf 8855148809891132719132) (lf 15772016811) (lf 15772016811)) (node (lf 1646791) (lf 1130511268542185492) (lf 1646791) (lf 1646791)) (node (lf 15906726091) (lf 108864805060676) (lf 15906726091) (lf 15906726091))) (node (node (lf 96217938911371) (lf 819744752982736926) (lf 96217938911371) (lf 96217938911371)) (node (lf 132504104607917) (lf 8855220876281263800364) (lf 132504104607917) (lf 132504104607917)) (node (lf 5839167571) (lf 882795697320525860) (lf 5839167571) (lf 5839167571)) (lf 9224480056519836713138)) (node (node (lf 118207768879251) (lf 954870336271843392) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107974297) (lf 7379562420672666271798) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056415) (lf 1071964473856475204) (lf 2056415) (lf 2056415)) (lf 3318163))) (node (node (node (lf 7158066364012550996100) (lf 3227975) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229436549) (lf 15033565280) (lf 125906229436549) (lf 125906229436549)) (node (lf 869299194305118384) (lf 792718755963994124) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443613413) (lf 135249863294996) (lf 16443613413) (lf 16443613413))) (node (node (lf 9597722763) (lf 89620399390744) (lf 9597722763) (lf 9597722763)) (node (lf 130304812884133) (lf 7527091322972686172188) (lf 130304812884133) (lf 130304812884133)) (node (lf 5167996939) (lf 792718756635082774) (lf 5167996939) (lf 5167996939)) (node (lf 8855504637150434525356) (lf 140753327095916) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1543675923) (lf 864785697394393132) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 105564659515436) (lf 1482805) (lf 1482805)) (node (lf 16443416773) (lf 1130511269750145062) (lf 16443416773) (lf 16443416773)) (lf 16577880247)) (node (node (lf 7896026202252887867526) (lf 13691805772) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953526425) (lf 8855337980866691924032) (lf 12953526425) (lf 12953526425)) (node (lf 15101304989) (lf 1107994370387132486) (lf 15101304989) (lf 15101304989)) (lf 3277077))) (node (node (node (lf 10000375941) (lf 3440987) (lf 10000375941) (lf 10000375941)) (node (lf 11879637157) (lf 7822203197156533583896) (lf 11879637157) (lf 11879637157)) (node (lf 55531042086981) (lf 1130485979371716622) (lf 55531042086981) (lf 55531042086981)) (node (lf 7986798631) (lf 135249997512726) (lf 7986798631) (lf 7986798631))) (node (node (lf 112709673787531) (lf 1179715) (lf 112709673787531) (lf 112709673787531)) (node (lf 91277957943850287122169870) (lf 123155772080156) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14832738445) (lf 16845668388) (lf 14832738445) (lf 14832738445)) (node (lf 1974385) (lf 9445795923012080205892) (lf 1974385) (lf 1974385))) (node (node (lf 83418980840614172431630340) (lf 900815587818102830) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002839869819446395028) (lf 7084369475098456277038) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430036119) (lf 1130511270421233712) (lf 14430036119) (lf 14430036119)) (lf 17248985273)) (node (node (lf 12416393353) (lf 711654512695427100) (lf 12416393353) (lf 12416393353)) (node (lf 1564843) (lf 117661435084876) (lf 1564843) (lf 1564843)) (node (lf 1843297) (lf 1153059509154873452) (lf 1843297) (lf 1843297)) (lf 3522847))) (node (node (node (lf 4765048839) (lf 3260777) (lf 4765048839) (lf 4765048839)) (node (lf 12416589961) (lf 7822320290746845429784) (lf 12416589961) (lf 12416589961)) (node (lf 14430052551) (lf 1071941932995690510) (lf 14430052551) (lf 14430052551)) (node (lf 13282160193960349040712) (lf 101166881374256) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7527046286980976582794) (lf 711654507528044572) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 62126769446957) (lf 7527136360068471586846) (lf 62126769446957) (lf 62126769446957)) (node (lf 1843405) (lf 15838961772) (lf 1843405) (lf 1843405)) (lf 141303419347177)) (node (node (lf 6641530511650192507012) (lf 878307492533633076) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7010591510958326464662) (lf 123156980039726) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1745049) (lf 891813891691561016) (lf 1745049) (lf 1745049)) (lf 2105473)) (node (node (lf 990895282651873428) (lf 783720902826508332) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4094009373) (lf 16845438984) (lf 4094009373) (lf 4094009373)) (node (lf 843843) (lf 107761266884616) (lf 843843) (lf 843843)) (lf 3359023)))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 954863186225037366) (lf 1351717) (lf 1351717)) (node (lf 12819292335) (lf 1107970729612066824) (lf 12819292335) (lf 12819292335)) (node (lf 7852597349) (lf 96766553096206) (lf 7852597349) (lf 7852597349))) (node (node (lf 10268778631) (lf 3449251) (lf 10268778631) (lf 10268778631)) (node (lf 26941055131661) (lf 7527046286976412385308) (lf 26941055131661) (lf 26941055131661)) (node (lf 13490512009) (lf 1062934734143586324) (lf 13490512009) (lf 13490512009)) (node (lf 62129722466349) (lf 135253084520516) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11745353871) (lf 954870333990141982) (lf 11745353871) (lf 11745353871)) (node (lf 16174686353) (lf 7822230229749414133804) (lf 16174686353) (lf 16174686353)) (node (lf 14430134419) (lf 1044925283906158628) (lf 14430134419) (lf 14430134419)) (lf 13724904574675183108148)) (node (node (lf 100615582834823) (lf 12885450816) (lf 100615582834823) (lf 100615582834823)) (node (lf 12953526455) (lf 8855301946572114755638) (lf 12953526455) (lf 12953526455)) (node (lf 1728667) (lf 1107993270875504708) (lf 1728667) (lf 1728667)) (lf 3178761))) (node (node (node (lf 2483101701) (lf 3293515) (lf 2483101701) (lf 2483101701)) (node (lf 10847144912193109418018) (lf 8855139800492854706200) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1153027620231119024) (lf 891797947766325260) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16443547813) (lf 9445624759837960749076) (lf 16443547813) (lf 16443547813))) (node (node (lf 7453250302387237781643) (lf 94568939913260) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707655931444491223180) (lf 7527136358968959959068) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1925323) (lf 1130511268676403222) (lf 1925323) (lf 1925323)) (node (lf 1957999) (lf 140753998184566) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 918841537910636588) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325255864357) (lf 8855355984270085161004) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470204565) (lf 1130531060959739942) (lf 134704470204565) (lf 134704470204565)) (lf 1112522164304265398)) (node (node (lf 13745439023113) (lf 14362632278) (lf 13745439023113) (lf 13745439023113)) (node (lf 499739) (lf 112163071557696) (lf 499739) (lf 499739)) (node (lf 1826911) (lf 1062977065811017832) (lf 1826911) (lf 1826911)) (lf 3424537))) (node (node (node (lf 13221666949) (lf 3375457) (lf 13221666949) (lf 13221666949)) (node (lf 12416589991) (lf 7379508360984463310872) (lf 12416589991) (lf 12416589991)) (node (lf 97926681115943859833552900) (lf 747682759824424974) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257863) (lf 6789194535126662774806) (lf 15638257863) (lf 15638257863))) (node (node (lf 86321394720901) (lf 783709901133471768) (lf 86321394720901) (lf 86321394720901)) (node (lf 96218744414351) (lf 8855211861385427648542) (lf 96218744414351) (lf 96218744414351)) (node (lf 1663175) (lf 11812429872) (lf 1663175) (lf 1663175)) (lf 62129856913457)) (node (node (lf 99516339626131) (lf 918829986596020270) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424767508531) (lf 100067235512366) (lf 65424767508531) (lf 65424767508531)) (node (lf 135804116066455) (lf 1130531061630828592) (lf 135804116066455) (lf 135804116066455)) (lf 17248886969)) (node (node (lf 253979) (lf 819740903752515612) (lf 253979) (lf 253979)) (node (lf 1466523) (lf 123159530176596) (lf 1466523) (lf 1466523)) (node (lf 1585337444088922204) (lf 1153052356893474926) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3260709))) (node (node (node (lf 13355786375) (lf 3244397) (lf 13355786375) (lf 13355786375)) (node (lf 828759099600830600) (lf 7896125281440327368728) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8486466154191170060422) (lf 1130538755930636302) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175145191) (lf 129754184122416) (lf 16175145191) (lf 16175145191))) (node (node (lf 25840603750411) (lf 810737553593761820) (lf 25840603750411) (lf 25840603750411)) (node (lf 97318524526737) (lf 7822338308443889827870) (lf 97318524526737) (lf 97318524526737)) (node (lf 1974473) (lf 16846323828) (lf 1974473) (lf 1974473)) (lf 16175177905)) (node (node (lf 7822230220957683957892) (lf 12080144436) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361651826838) (lf 100067638165556) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008923978503880856) (lf 1071957876786708536) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 70926084087873)) (node (node (lf 10551960982613777399830) (lf 918828891647868972) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12685058221) (lf 1130494775062216712) (lf 12685058221) (lf 12685058221)) (node (lf 1925349) (lf 130851011411976) (lf 1925349) (lf 1925349)) (lf 3244337)))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 10773348927598900822020) (lf 954868683783176256) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 70922862534705) (lf 698139315498287116) (lf 70922862534705) (lf 70922862534705)) (node (lf 7315693605) (lf 90169885884436) (lf 7315693605) (lf 7315693605))) (node (node (lf 13490004101) (lf 3359103) (lf 13490004101) (lf 13490004101)) (node (lf 59926672416781) (lf 6715398554930970476572) (lf 59926672416781) (lf 59926672416781)) (node (lf 13490495625) (lf 1098963531162615828) (lf 13490495625) (lf 13490495625)) (node (lf 13429734148749316948012) (lf 130855172161606) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 9731956877) (lf 13087522846) (lf 9731956877) (lf 9731956877)) (node (lf 3691421747) (lf 7527091331768779194412) (lf 3691421747) (lf 3691421747)) (node (lf 12544308438262509879364) (lf 1071946881670430756) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 16443416757)) (node (node (lf 118209782145171) (lf 1080973874818842696) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953526453) (lf 7822338321638029361206) (lf 12953526453) (lf 12953526453)) (node (lf 1810525) (lf 1044943975603830854) (lf 1810525) (lf 1810525)) (lf 3293449))) (node (node (node (lf 4630618117) (lf 3424597) (lf 4630618117) (lf 4630618117)) (node (lf 11745419399) (lf 86871619387416) (lf 11745419399) (lf 11745419399)) (node (lf 614467) (lf 1130533258238197772) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 96767089967126) (lf 7449944167) (lf 7449944167))) (node (node (lf 24740957888517) (lf 105564056191040) (lf 24740957888517) (lf 24740957888517)) (node (lf 1433647) (lf 8855337961075482624028) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 1130531059885998102) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194347) (lf 9445525690541763067942) (lf 16175194347) (lf 16175194347))) (node (node (lf 46731190509587) (lf 11544059948) (lf 46731190509587) (lf 46731190509587)) (node (lf 103916265447573) (lf 116559775957036) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104422856248672326) (lf 1130534359494672422) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 16577896633)) (node (node (lf 1261021641035644936) (lf 15033983072) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 417835) (lf 8855401031261475225664) (lf 417835) (lf 417835)) (node (lf 778327) (lf 1099005862830047336) (lf 778327) (lf 778327)) (lf 3440925))) (node (node (node (lf 1543577607) (lf 3490145) (lf 1543577607) (lf 1543577607)) (node (lf 15637880999) (lf 7379517368183718068248) (lf 15637880999) (lf 15637880999)) (node (lf 8412634141899923931268) (lf 1130504671069667342) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 101166076067876) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552868493) (lf 864774695634100248) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781442908838841073806) (lf 6715425577628246376478) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1958087) (lf 13153894427) (lf 1958087) (lf 1958087)) (lf 70926084153393)) (node (node (lf 99516339658901) (lf 1080971124630487086) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424633258023) (lf 105564793733166) (lf 65424633258023) (lf 65424633258023)) (node (lf 1761493) (lf 1130534360165761072) (lf 1761493) (lf 1761493)) (lf 2056435)) (node (node (lf 1269899) (lf 963856091828633628) (lf 1269899) (lf 1269899)) (node (lf 2056347) (lf 131956428636256) (lf 2056347) (lf 2056347)) (node (lf 1843421) (lf 81372987424776) (lf 1843421) (lf 1843421)) (lf 3211559))) (node (node (node (lf 11208417415) (lf 3309935) (lf 11208417415) (lf 11208417415)) (node (lf 1044936280432230536) (lf 117657945423896) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 57729259986953) (lf 16845537300) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908965) (lf 140749300564016) (lf 1908965) (lf 1908965))) (node (node (lf 96216999387275) (lf 878307490923020316) (lf 96216999387275) (lf 96216999387275)) (node (lf 16174686383) (lf 117658348077086) (lf 16174686383) (lf 16174686383)) (node (lf 1974417) (lf 17181139072) (lf 1974417) (lf 1974417)) (lf 9445818464107210014896)) (node (node (lf 47830836387863) (lf 878307492667850806) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339772813337) (lf 105565196386356) (lf 31339772813337) (lf 31339772813337)) (node (lf 778267) (lf 1130538758749208632) (lf 778267) (lf 778267)) (lf 141303352131776)) (node (node (lf 999886538786652302) (lf 11543904300) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592311) (lf 882790748243132424) (lf 4362592311) (lf 4362592311)) (node (lf 1925351) (lf 7305658325498614562824) (lf 1925351) (lf 1925351)) (lf 3424567)))) (node (node (node (node (lf 1335435) (lf 3293509) (lf 1335435) (lf 1335435)) (node (lf 12148056197) (lf 13691387980) (lf 12148056197) (lf 12148056197)) (node (lf 11806492703664705601584) (lf 16845471756) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 15906709733) (lf 108861583835156) (lf 15906709733) (lf 15906709733))) (node (node (lf 7379382255801213173892) (lf 3473791) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130303739125925) (lf 8855220867485170778140) (lf 130303739125925) (lf 130303739125925)) (node (lf 1908937) (lf 16845553686) (lf 1908937) (lf 1908937)) (node (lf 132507057823917) (lf 130857453863016) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9731940489) (lf 878297596391964716) (lf 9731940489) (lf 9731940489)) (node (lf 16308936883) (lf 7379562415175108132908) (lf 16308936883) (lf 16308936883)) (node (lf 14295916693) (lf 792724804284579878) (lf 14295916693) (lf 14295916693)) (lf 7986798679)) (node (node (lf 118209782145159) (lf 1008918477656555596) (lf 118209782145159) (lf 118209782145159)) (node (lf 1515701) (lf 116560447045686) (lf 1515701) (lf 1515701)) (node (lf 6241820749) (lf 1071965573368102982) (lf 6241820749) (lf 6241820749)) (lf 3293453))) (node (node (node (lf 9463472261) (lf 3490135) (lf 9463472261) (lf 9463472261)) (node (lf 15503515783) (lf 7822194189957278826520) (lf 15503515783) (lf 15503515783)) (node (lf 1663171) (lf 1107970729880502284) (lf 1663171) (lf 1663171)) (node (lf 7986864231) (lf 127553416003606) (lf 7986864231) (lf 7986864231))) (node (node (lf 9887652997285959254020) (lf 112163273441356) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 25841409253391) (lf 7896161312436369653788) (lf 25841409253391) (lf 25841409253391)) (node (lf 13758980237) (lf 1130537656955863062) (lf 13758980237) (lf 13758980237)) (node (lf 16175194287) (lf 9445840948013237714992) (lf 16175194287) (lf 16175194287))) (node (node (lf 29139004465157) (lf 864786790262095907) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702322458773) (lf 7527082325669036064814) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134471) (lf 1153059504457252902) (lf 14430134471) (lf 14430134471)) (lf 2023657)) (node (node (lf 10268893321) (lf 702645114417414168) (lf 10268893321) (lf 10268893321)) (node (lf 1548459) (lf 8855355999663247949896) (lf 1548459) (lf 1548459)) (node (lf 15101321375) (lf 1130534364192292972) (lf 15101321375) (lf 15101321375)) (lf 3359007))) (node (node (node (lf 2617368583) (lf 3309923) (lf 2617368583) (lf 2617368583)) (node (lf 15637815461) (lf 7527136356769936703512) (lf 15637815461) (lf 15637815461)) (node (lf 47833655336967) (lf 1130512367651176462) (lf 47833655336967) (lf 47833655336967)) (node (lf 9076870068535266164902) (lf 96768163708966) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552966797) (lf 1080953530968047640) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450033) (lf 7084369466302363254814) (lf 1450033) (lf 1450033)) (node (lf 1958031) (lf 13288824902) (lf 1958031) (lf 1958031)) (lf 16175194349)) (node (node (lf 99516339626117) (lf 13087653934) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407855638) (lf 112161863598126) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761433) (lf 1130538758212337712) (lf 1761433) (lf 1761433)) (lf 1720445434319454270)) (node (node (lf 10478164998020038606860) (lf 783713206245113886) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362575917) (lf 698139315229851656) (lf 4362575917) (lf 4362575917)) (node (lf 942181) (lf 90169080578056) (lf 942181) (lf 942181)) (lf 3326247))) (node (node (node (lf 1122313) (lf 3539315) (lf 1122313) (lf 1122313)) (node (lf 11745468587) (lf 6641539521041959993372) (lf 11745468587) (lf 11745468587)) (node (lf 13490512069) (lf 1130494775867523092) (lf 13490512069) (lf 13490512069)) (node (lf 1908937) (lf 129754720993336) (lf 1908937) (lf 1908937))) (node (node (lf 9731956871) (lf 10469531676) (lf 9731956871) (lf 9731956871)) (node (lf 12953460909) (lf 7379481350381815316524) (lf 12953460909) (lf 12953460909)) (node (lf 16174915729) (lf 792723704772952100) (lf 16174915729) (lf 16174915729)) (lf 16577896691)) (node (node (lf 47832447049751) (lf 12215148598) (lf 47832447049751) (lf 47832447049751)) (node (lf 1405158271937331224) (lf 116560312827956) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1810635) (lf 1044942876092203076) (lf 1810635) (lf 1810635)) (lf 3219847)) (node (node (lf 303139) (lf 918829991159496750) (lf 303139) (lf 303139)) (node (lf 4228309023) (lf 1044920334828765192) (lf 4228309023) (lf 4228309023)) (node (lf 1990891) (lf 81373255860236) (lf 1990891) (lf 1990891)) (lf 3277113))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 12080775220) (lf 1368227) (lf 1368227)) (node (lf 12953575607) (lf 1130534357481406472) (lf 12953575607) (lf 12953575607)) (node (lf 8929278100447367282850) (lf 129751768203276) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1188989885655097350) (lf 3342709) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 15771984011) (lf 86871887822876) (lf 15771984011) (lf 15771984011)) (node (lf 15638012103) (lf 891797948303196180) (lf 15638012103) (lf 15638012103)) (node (lf 9224444023324234301610) (lf 127556503011396) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671480971) (lf 878301993499017246) (lf 10671480971) (lf 10671480971)) (node (lf 132503030833297) (lf 95669054717996) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430150867) (lf 1130511269615927332) (lf 14430150867) (lf 14430150867)) (lf 2007157)) (node (node (lf 87421443301511) (lf 1080969474624847936) (lf 87421443301511) (lf 87421443301511)) (node (lf 12416639157) (lf 7527136373262611120182) (lf 12416639157) (lf 12416639157)) (node (lf 1826971) (lf 1130534361507938372) (lf 1826971) (lf 1826971)) (lf 3350935))) (node (node (node (lf 1089541) (lf 3293511) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 16107307120) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9445602264933595545776) (lf 1130500272888872972) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15906676933) (lf 140747421515796) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476770955) (lf 107212585435160) (lf 11476770955) (lf 11476770955)) (node (lf 130303739076749) (lf 7822239228152575868956) (lf 130303739076749) (lf 130303739076749)) (node (lf 12175328511995280900106) (lf 1130500273559961622) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1080994218401956012) (lf 135255903092846) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 10134659219) (lf 878307491996762156) (lf 10134659219) (lf 10134659219)) (node (lf 31339638579237) (lf 7527172396562072010796) (lf 31339638579237) (lf 31339638579237)) (node (lf 14295802005) (lf 891803996086911014) (lf 14295802005) (lf 14295802005)) (lf 16577781975)) (node (node (lf 7896026205551489900678) (lf 14228414548) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1515673) (lf 109964048269376) (lf 1515673) (lf 1515673)) (node (lf 14832804045) (lf 1130538759688732742) (lf 14832804045) (lf 14832804045)) (lf 3162391))) (node (node (node (lf 11074117765) (lf 3490139) (lf 11074117765) (lf 11074117765)) (node (lf 12416508069) (lf 95667712540696) (lf 12416508069) (lf 12416508069)) (node (lf 46734412128261) (lf 10403037198) (lf 46734412128261) (lf 46734412128261)) (node (lf 6912794663) (lf 140747555733526) (lf 6912794663) (lf 6912794663))) (node (node (lf 95118293049483) (lf 1597584) (lf 95118293049483) (lf 95118293049483)) (node (lf 97318524510375) (lf 131951865233436) (lf 97318524510375) (lf 97318524510375)) (node (lf 15906480269) (lf 11141341222) (lf 15906480269) (lf 15906480269)) (node (lf 62129856946281) (lf 9445795924111591833670) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 86321931657363) (lf 900827139535339566) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857884217955877012) (lf 7379517380278345973806) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16577650839) (lf 891809493645049904) (lf 16577650839) (lf 16577650839)) (lf 2007273)) (node (node (lf 828746454143238280) (lf 774704907478728732) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564827) (lf 123158993305676) (lf 1564827) (lf 1564827)) (node (lf 1585337444088922204) (lf 1099009161364930670) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3178789))) (node (node (node (lf 9597689991) (lf 3309929) (lf 9597689991) (lf 9597689991)) (node (lf 15637881009) (lf 7896107267041817853976) (lf 15637881009) (lf 15637881009)) (node (lf 15503909063) (lf 1130534357884059662) (lf 15503909063) (lf 15503909063)) (node (lf 1621353597059760200) (lf 107763951239216) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7527046286980775231620) (lf 774708756574732316) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1369155862660497452) (lf 7896071241543333707806) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1974477) (lf 16846258284) (lf 1974477) (lf 1974477)) (lf 16175177961)) (node (node (lf 7822122132367603810436) (lf 900827139937992756) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076653869361651925158) (lf 131953073193006) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843401) (lf 1130512370469748792) (lf 1843401) (lf 1843401)) (lf 8657969249)) (node (node (lf 990895282651873420) (lf 819749699845537836) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953559221) (lf 738675560167014408) (lf 12953559221) (lf 12953559221)) (node (lf 942147) (lf 108860778528776) (lf 942147) (lf 942147)) (lf 3457327)))) (node (node (node (node (lf 1335429) (lf 3473729) (lf 1335429) (lf 1335429)) (node (lf 10773132750418740527108) (lf 12214992950) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12819292319) (lf 1130538755527983112) (lf 12819292319) (lf 12819292319)) (node (lf 7047258181) (lf 135249460641806) (lf 7047258181) (lf 7047258181))) (node (node (lf 84122371432581) (lf 3187075) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926403964965) (lf 7895981168451274506268) (lf 59926403964965) (lf 59926403964965)) (node (lf 128106595147913) (lf 1130533258775068692) (lf 128106595147913) (lf 128106595147913)) (node (lf 13429734148749317144652) (lf 140750642741316) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 6420178585566483398790) (lf 963877533244899358) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 132504104607889) (lf 8855247897879028072492) (lf 132504104607889) (lf 132504104607889)) (node (lf 8929188018558074372242) (lf 1130531060825522212) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1675403389523623988)) (node (node (lf 118209782161559) (lf 13087801408) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639129) (lf 105565330604086) (lf 12416639129) (lf 12416639129)) (node (lf 2056395) (lf 1130538759554515012) (lf 2056395) (lf 2056395)) (lf 3211529))) (node (node (node (lf 4630585349) (lf 3457357) (lf 4630585349) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 85772107743256) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1153027620096901296) (lf 1044920335097200652) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15369543845) (lf 9445777882225291624468) (lf 15369543845) (lf 15369543845))) (node (node (lf 1155085) (lf 107213927612460) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486540) (lf 7822284264148849655836) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1663115) (lf 891797948437413910) (lf 1663115) (lf 1663115)) (node (lf 7584210991) (lf 9445525689442251440164) (lf 7584210991) (lf 7584210991))) (node (node (lf 1220629) (lf 1080958479508570156) (lf 1220629) (lf 1220629)) (node (lf 64325255864341) (lf 112161729380396) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002017000365523092) (lf 1062940781927301158) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17249001717)) (node (node (lf 31337759301653) (lf 14362001475) (lf 31337759301653) (lf 31337759301653)) (node (lf 516147) (lf 7896161332227578953792) (lf 516147) (lf 516147)) (node (lf 6510338135) (lf 1130533264412213352) (lf 6510338135) (lf 6510338135)) (lf 3522841))) (node (node (node (lf 13221798021) (lf 3408225) (lf 13221798021) (lf 13221798021)) (node (lf 11879637129) (lf 7896017195049270280216) (lf 11879637129) (lf 11879637129)) (node (lf 117111747289221) (lf 1130494775464869902) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257831) (lf 9076590800270807924758) (lf 15638257831) (lf 15638257831))) (node (node (lf 95117487743109) (lf 878297595049787416) (lf 95117487743109) (lf 95117487743109)) (node (lf 131403384938639) (lf 94568603549726) (lf 131403384938639) (lf 131403384938639)) (node (lf 1958091) (lf 16845766704) (lf 1958091) (lf 1958091)) (lf 70926084202545)) (node (node (lf 117108525670547) (lf 918841538044854318) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772698647) (lf 7379562416274619760686) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798001593970114710) (lf 1062946279485440048) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105529)) (node (node (lf 1286299) (lf 864776900026302492) (lf 1286299) (lf 1286299)) (node (lf 2056371) (lf 131955623329876) (lf 2056371) (lf 2056371)) (node (lf 193522637217886) (lf 1153059509289091182) (lf 193522637217886) (lf 193522637217886)) (lf 3309861))) (node (node (node (lf 10134610055) (lf 3309933) (lf 10134610055) (lf 10134610055)) (node (lf 1044936280432230564) (lf 8855355973274968883224) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1646665) (lf 698140415546802196) (lf 1646665) (lf 1646665)) (node (lf 1908967) (lf 130853695766576) (lf 1908967) (lf 1908967))) (node (node (lf 9961448981879698046982) (lf 878300893853155356) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 132503030849709) (lf 7896125284738862252062) (lf 132503030849709) (lf 132503030849709)) (node (lf 1646737) (lf 16509747227) (lf 1646737) (lf 1646737)) (lf 17248952553)) (node (node (lf 7822230220957885309060) (lf 13087703092) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076653868811560468630) (lf 7527136372163099492404) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778333) (lf 1130534360702631992) (lf 778333) (lf 778333)) (lf 17248952513)) (node (node (lf 10551960982613777399822) (lf 954857688666898476) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12685058205) (lf 792718755695558664) (lf 12685058205) (lf 12685058205)) (node (lf 1990885) (lf 134149546344456) (lf 1990885) (lf 1990885)) (lf 3309873)))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 1335431) (lf 1335431)) (node (lf 12148121765) (lf 1080969473349779520) (lf 12148121765) (lf 12148121765)) (node (lf 11806208975238779568176) (lf 1130484879725854732) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852564549) (lf 96766955749396) (lf 7852564549) (lf 7852564549))) (node (node (lf 10268844169) (lf 3383707) (lf 10268844169) (lf 10268844169)) (node (lf 59926403915789) (lf 7527055294175667142684) (lf 59926403915789) (lf 59926403915789)) (node (lf 15638012101) (lf 1130537656821645332) (lf 15638012101) (lf 15638012101)) (node (lf 13429734148748914294828) (lf 135253218738246) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 9731956873) (lf 783720896249823267) (lf 9731956873) (lf 9731956873)) (node (lf 92487031301390908245950482) (lf 7822239236948668891180) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12544200348022960848916) (lf 1098968479434702884) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 1103514964915290292)) (node (node (lf 100615985488007) (lf 13423108168) (lf 100615985488007) (lf 100615985488007)) (node (lf 106115288703129) (lf 7896125297933001785398) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510321749) (lf 1130531063107223622) (lf 6510321749) (lf 6510321749)) (lf 3326217))) (node (node (node (lf 2483200005) (lf 3359063) (lf 2483200005) (lf 2483200005)) (node (lf 15503581351) (lf 6715389545532692463640) (lf 15503581351) (lf 15503581351)) (node (lf 680003) (lf 1071941932861472780) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 101165136543766) (lf 7986815079) (lf 7986815079))) (node (node (lf 42333143932933) (lf 107215269789760) (lf 42333143932933) (lf 42333143932933)) (node (lf 26941189316623) (lf 109961632350236) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249124496039062568972) (lf 1130533258909286422) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132507192090799) (lf 9076626843361478115376) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 29139004497941) (lf 11543273516) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973625493) (lf 117659287601196) (lf 101716973625493) (lf 101716973625493)) (node (lf 12617996332616565440534) (lf 1130537658029604902) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 17249001705)) (node (node (lf 1261038683667218452) (lf 16107462768) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 11584834534455200006170) (lf 117660629778496) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6376054815) (lf 1108013062084804712) (lf 6376054815) (lf 6376054815)) (lf 3473693))) (node (node (node (lf 2617319431) (lf 3514795) (lf 2617319431) (lf 2617319431)) (node (lf 15637733513) (lf 8855256894083166552088) (lf 15637733513) (lf 15637733513)) (node (lf 8412670170696942895236) (lf 882790748645785614) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781959) (lf 129753378816036) (lf 16577781959) (lf 16577781959))) (node (node (lf 95118293049477) (lf 864780748853870616) (lf 95118293049477) (lf 95118293049477)) (node (lf 8781505959783715651726) (lf 7527082316872943042590) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1630351) (lf 13154607172) (lf 1630351) (lf 1630351)) (lf 13577380161132323242032)) (node (node (lf 117108525703317) (lf 11677319203) (lf 117108525703317) (lf 117108525703317)) (node (lf 65424633258007) (lf 8855337970971087274030) (lf 65424633258007) (lf 65424633258007)) (node (lf 1843415) (lf 1098975076504469552) (lf 1843415) (lf 1843415)) (lf 2056427)) (node (node (lf 1286173) (lf 1080949682140479516) (lf 1286173) (lf 1286173)) (node (lf 9224227824150015983770) (lf 698134917183275016) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2105569) (lf 82472499068936) (lf 2105569) (lf 2105569)) (lf 3227943))) (node (node (node (lf 13355901063) (lf 3342703) (lf 13355901063) (lf 13355901063)) (node (lf 1044936280432214152) (lf 123155503644696) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 57729259970569) (lf 738675560972320788) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145161) (lf 107764488110136) (lf 16175145161) (lf 16175145161))) (node (node (lf 9731956875) (lf 954852741669879836) (lf 9731956875) (lf 9731956875)) (node (lf 106114751783057) (lf 123155906297886) (lf 106114751783057) (lf 106114751783057)) (node (lf 16174915785) (lf 17181925504) (lf 16174915785) (lf 16174915785)) (lf 1990771)) (node (node (lf 47832447000599) (lf 900827140072210486) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953558553) (lf 8855337974269622157364) (lf 35737953558553) (lf 35737953558553)) (node (lf 12765570287955020955674) (lf 1153022670079524920) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3162371)) (node (node (lf 999903581552459926) (lf 819750799357165614) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592303) (lf 1130511267736879112) (lf 4362592303) (lf 4362592303)) (node (lf 1990887) (lf 8560172030501967134728) (lf 1990887) (lf 1990887)) (lf 3506487)))) (node (node (node (node (lf 1597579) (lf 3342661) (lf 1597579) (lf 1597579)) (node (lf 15369412773) (lf 1080980468466057300) (lf 15369412773) (lf 15369412773)) (node (lf 11806492703664705568816) (lf 738675560435449868) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 16443580645) (lf 127553281785876) (lf 16443580645) (lf 16443580645))) (node (node (lf 1138699) (lf 3506559) (lf 1138699) (lf 1138699)) (node (lf 97318390243469) (lf 95667980976156) (lf 97318390243469) (lf 97318390243469)) (node (lf 1646729) (lf 738675561106538518) (lf 1646729) (lf 1646729)) (node (lf 132507057627309) (lf 135255500439656) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11879456909) (lf 810742501865848876) (lf 11879456909) (lf 11879456909)) (node (lf 12282388627) (lf 7822284272944942678060) (lf 12282388627) (lf 12282388627)) (node (lf 134704470319301) (lf 1130500274633703462) (lf 134704470319301) (lf 134704470319301)) (lf 7986667575)) (node (node (lf 6715326495144419672198) (lf 1008918479804039244) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416622745) (lf 117659958689846) (lf 12416622745) (lf 12416622745)) (node (lf 6241820701) (lf 1130534361642156102) (lf 6241820701) (lf 6241820701)) (lf 3162383))) (node (node (node (lf 10000343173) (lf 3539287) (lf 10000343173) (lf 10000343173)) (node (lf 100617059360903) (lf 8855211858086892765208) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728707) (lf 1153006726154289164) (lf 1728707) (lf 1728707)) (node (lf 7449927751) (lf 129752439291926) (lf 7449927751) (lf 7449927751))) (node (node (lf 9887797121270128132100) (lf 131952335257712) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 34637770711055) (lf 116558702215196) (lf 34637770711055) (lf 34637770711055)) (node (lf 14832738501) (lf 1130538756467507222) (lf 14832738501) (lf 14832738501)) (node (lf 16040943791) (lf 7305793459875714990136) (lf 16040943791) (lf 16040943791))) (node (node (lf 46731190509573) (lf 864786796906020910) (lf 46731190509573) (lf 46731190509573)) (node (lf 6936804533563976614036) (lf 7822230230848925761582) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134423) (lf 828759098861748272) (lf 14430134423) (lf 14430134423)) (lf 2023609)) (node (node (lf 12416393367) (lf 810731505474502680) (lf 12416393367) (lf 12416393367)) (node (lf 1548443) (lf 116561655005256) (lf 1548443) (lf 1548443)) (node (lf 1827031) (lf 1099008061853302892) (lf 1827031) (lf 1827031)) (lf 3408159))) (node (node (node (lf 4764852231) (lf 3178857) (lf 4764852231) (lf 4764852231)) (node (lf 12416491657) (lf 7822284261949826400280) (lf 12416491657) (lf 12416491657)) (node (lf 12027736542807803314182) (lf 1044920335231418382) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1908841) (lf 130853024677926) (lf 1908841) (lf 1908841))) (node (node (lf 6346382602072256233604) (lf 10939990040) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737416622125) (lf 7527091324072197799966) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040648847) (lf 16845946950) (lf 16040648847) (lf 16040648847)) (lf 16175194345)) (node (node (lf 117108525670533) (lf 819754099167117364) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730988573316399126) (lf 7896161322331974303790) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1843413) (lf 1153059505128341552) (lf 1843413) (lf 1843413)) (lf 1720445434319323198)) (node (node (lf 85837127663780156267462668) (lf 864777999537930270) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575901) (lf 1130484879457419272) (lf 4362575901) (lf 4362575901)) (node (lf 827459) (lf 91268592222216) (lf 827459) (lf 827459)) (lf 3375405))) (node (node (node (lf 1188963496369373188) (lf 3178869) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11611234443) (lf 6715326497336932417564) (lf 11611234443) (lf 11611234443)) (node (lf 13490512069) (lf 792718756500865044) (lf 13490512069) (lf 13490512069)) (node (lf 7449976939) (lf 130854232637496) (lf 7449976939) (lf 7449976939))) (node (node (lf 96217938927759) (lf 13087506460) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879686289) (lf 7527055302971760164908) (lf 11879686289) (lf 11879686289)) (node (lf 16174882961) (lf 1130500274499485732) (lf 16174882961) (lf 16174882961)) (lf 16443662547)) (node (node (lf 84023517546404981246148614) (lf 12214362166) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1405158271937314840) (lf 117659824472116) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 2056413) (lf 1130531062973005892) (lf 2056413) (lf 2056413)) (lf 3227907)) (node (node (lf 319523) (lf 954858788178526254) (lf 319523) (lf 319523)) (node (lf 516151) (lf 1130531058946473992) (lf 516151) (lf 516151)) (node (lf 1925315) (lf 8707529812508821061644) (lf 1925315) (lf 1925315)) (lf 3309881))))))
set_option maxRecDepth 524288 in
private def p30184 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e9a809c34f04613d2e21c80491e953ffe02c8fff010902260ff80889f7319fc34941f783ee3ee2808c12502fd3d36326843b09163d32807c5f90bf600927f9c43306b2190c8028ff3104d3d2e26484548c9710ec325848b1e95403631f845e9117016422f481d9012222a3c2c78510393e760ff8057011319147ce40878d061a92000c08700020222805c431005e112a801c439200540263238f80a00f0a141eb5003809a400a802c1ff0c8e08c2801c49708ad3e360ff81b1069e3e340435001856e08ba7ffc7971ffb20244148f969ff701140744ff990ce199a434c8690fb93f4e1a7832f1ec63f4a7fbc009003218ac29284569feb149c0b34fe99fd21f727f9c84b0fb53fbe4138fef0cc13fc630586669fdf212c4334fed9eda217a7f5c2b9045d3fa6404882908bd3dd621d84831ee91bf637e862b0c0d3dde31585251eed3bbe21c8eee800b01540bf800501093f9e1ac8fd290d3202443486628c87190c29984609fcb3f3402c88671fc702143cac84b0f290db632b806d08d90dae1b583c306d93f8601e81111f693d960fe8f649fa707fc7e94fdf834a068c006810101393f760ff835104623e0c33448898fae1e8644487a09fb7180c2fb8f4c9fb30034004819e9faf00240d04fd583fe08bc7c580849fa718ec03082308f5307fc09281af069e08c40bf87d9069321cc3d44163843a058c1a2c34907760d127e8cb75034f0f6c1ee8b108347069c00a81a28d570fe42d98f5e8d4f006c0648ef28bdb1aac2f686a68fc721ec3f14fcf83c6049c7794fcd8c72199a7e5c62f044d3f2634186c29f8f029406f4fc5820e00927e1c40d06c93f0630280249f7f049c0d04fb3901221a23f0cfb30fc13ef631d80651f77199c3bcc77910bd084e0fe8033052e084a7dcc0a5021d3ede2df85929f6b02940714fb39126226277ec1d11dfa164a7d8c2070487196412144b9881212e27d7c3a3085907de2e181f69f5b2284403c3b7102a201a7d5c35d111b226c3fac88d0fe93ea615582b304fe03820fcc41103f1079e0e781e69f4f0e8c2124fa588121b0a7d1c0a501c13e860ea81cf01c1220644888809f3f082413f80249f0301647c04f9d86a208c27cdc409084920863c687798ef2208422f4f99802e181a7cbc64708bf10cc22f4f958866019423048838f9a21cc4414f9386320f5a7c8c3bf07a20aa27c7c2070caa181a7c6c2311f173bac3c6453f825614fc2874f8981061f263e488910f1d218e43187ed91121fb27c3c6651f0b08bc7c1ceeb10bd1fa644787e89f0310cc22f8f7f81063df6410888f0f193dee13e82d09ef335cc1958c96906b223441a4f77887212647bac04308ad3dce30387550e02164a7b8c3f708313dbe42785ca889310c42244f6d911e20827b5c1fd04253da6034809c8dff1d5437f4f678f361f2a37fc6ff0b253d961958611006e08527b1c37b0fa6223c3fc40e9824e059a072c0e5001603a2778c40f1de13d860e683fd02e607b27afc5cd083a3d7642a8857102115ce0e881f6897309f417582d6896f12dc2b984b89eb7165c2e34f598a7210be3c487c082df2ee43b48bd482d305a4006816e885b10bc1dc842c8efb0134229477b800e1df43bd44bd815212f40714f578b9a1d847aacedf10993c461758f108f5b22343d64f538c4211427a8c6cd0c6a19a27a7c61104253cbe21d8f2e9e9b15142364f4b8a8611b2166c6350d9619a2055c0ab059a043a7a4c32107ad3d1e18c83669e8b01340b54f439e621fea3fec8730ff93d0625f85929e7f10e4102804f00493cf62fc85eb08b2138c22b4f3b8b4e164a442cf370ccd21c644788708f0b1e144424549899a134c2a485929e73319c63285929e6f3cc44304f358c5e013c22a4f3390962072798c8910f913cbe2a2848508d91f46093804b067a05aa3c3c7870fa102b60ea80ac9e5b08640124f2589ae135416b47bd9e4a1ef2795c6ad05ad3ca642685cc9e4f081c1214f25912e21320a7c15f029e0092791c4d71a8d07962d481e49e43383426b8e6883f3170c0e8810d03f13c660e78f189e3f081c32d82429e3b0fac215481b90361e6e444879a9e2f073c78b47a590e61e92436c88910d9206644888189e3721b4444881a906f225c41b483d8f66213a41dc85710791e263c4883a8fef20f442b87f69e3316ac78bc3eb03cd3c5640e884b0f9d10862d584209e272064448886090f30bc478746d790f21b5a44ac27d05a521e644a889710f13c461f484249e1f0e842124f0d872e3b5a785c36f07960b6a784c0d903cd3c1e104820b07ad3c1613e82ae9e0720343d9c8930f653c0610b83ed05513bfe1ee8b2a9dfb04ac0fb48bb887a10fc2c948b9917622e40124efb8a0a14e277cc3191def09f41f683d69deb0fbc0aa841e9de7079c0f183ef02d53bc60e8818903ed3bbe31584569ddb1f1c775c88f0fa5204e76883a88f171e2c409485b8ef2216c2f447e790f61f9a3f2c8970fc93ba609380249dcf07440fc4ee590163b8e44b87bc9dc3227c3e1c8570f853b7e44b88949dbb109476dc3bb06cd3b661ca8ed787ce109276ac3ed05553b4e20e8ed1912a225c4054421839e03741f881e683cb073c0ab81e4883f073c0f243a988420ea420f4ecf8396166c1ef81da8ba307342d983f903d9173e2e8856f0b9d3b361bb83f5083d3b2e34383d10b25) (ReplayFast.packedGroup 6 0x435e3208846a1a70cb486950d58c361122865c6410052432a869c6190429434631f90cf80523e02857c31906d13d0e7a1837a828b42bc0a250cd8c8208ba865c2c101063e2c1174f7d89021152040c053201a3df40404f69837a3da284ad0950891432602e90c0a18f00cc1488f6aa18b00e41958214a18701841a79040a18302844444fbb80ca18ec30784711f7520b641a882ca17700ec23890bb042942ce8598860a17f0c64206836890c70b9c4318668a17b0614096509d9e62427285dcf3110c23f327dbc5071f6d42e640f8787042942de84487c6a16b3d943088884a1673cc410a50b18b8615ca857c7a50f9942161a79084a15b0554855c3ef0b56107a7f4c03b089608542888fe8a1530b3c853c6551e4d148e20783688a3b148c28e50a587161092851c407084d20962e587f1109d017e02f900d05762092850c1271e89427e18c833ea13b21843304fef9fde117a84dc2bb0d65426630e9034a12f17d435050959e261982849c40b0855206e30980a1006a0a5405f881b089142462058fd4a11f1ecc767508d877a079a809c0612025422e42f90899eda3e5a843c60f0ccd1bf634186fca10b183c118508382a204b2840c60d0ccd41fe30b844aa0fb05dc230507b8a4e115a83cc60f112119ae33580f0a0ef010c310845491130adc44450758e9610b2839c3eb083d41c620581f2a0df103c0f947a1869e3ff23bfc31b025919ae3d0877e8cd319ac2ec86688a5b14b4777506d80da3e1a835c4ab015941a66848d0b0b253c2e2068f0aa0cf170c0fa5065838a09ba831c0691fb940e602e9038a0c318ec117505f8c1e199282ec65308d9416e42f8662a0b3017c7f247dd8fba3e5a82bc60d0cd54146313845496ef2e44534837516ed410e0938fdca07719d439e87470e0a181a818c40d06cd40ae06080248ee71dcc21650218b7a3b9a7f9c5a503c522260788889045d3f967cb8647056e1f7641487dd045d3f7e3b7842c9fbb06840d2840f1fab170c7734fcf8e8210b27dcc65b08d93e1e326846c8a3f22ec82144838906147a7a7c06f1fbd3c2631d8fdc9de7015c7ea4ecb88ea3f9244bc1cf1f9d224e0e78ef2912318ec7c3488f8c1640c243ec63b207521ee31d905090e7015c7b1485d8eae3b2a42bc43920ad215602990388c8b0d44322484b80ae40aa424c6c91f71211e02b90008dfb10e437e484580ca3fca321c4330c85210e0329020908307f47a741db8396076a0f7c1cd03dd20562d58f08842307f4108420f83fa083a10ac1fd042907760e581dc83bf072c0ef41d983960762226c431089907c60e681f083db07340f6422b83fe08aa230c43308c108be0ff822e845b07fc11644638866118a3e2c8150f891eee40a87ba8f5f20543d7480390ae200a404c85710a91e8e40487a28f2f20243cb44a79096129a3c1c84b0f05209e42588268f3b212c3ce482f90f620ba415c87b10551fc644987f08f03224c3c04805912e20123f9c8970fe50c5e43983168f3322443cc4777911e1dda37dc87d0df517a642e85e88aef21242bb482d908a15da402c8410aed200e42385768fe3210c2bb44a7905a129a1dbc805076d1e0640183b6862f1fc418b40078f02001a3bfc77f000d1dde3bb80068f071e0c00347e9839e1fa2806c05f20193f6e03b8fdaa00b01948024fcb840a3f2a109c615042514fe21f853e9f2f01947cb477d88721df2788c4091e213d4e21c8f529e5f01dc79740ab80e202aa096c1d302591c163aa87048513082414441e1839e07820f1c1cf03c507a60e781e8844f081411344538872114a22cc43908b11a1e3ab868688db10ec236450f887e143a0fac1d103e907ee0e881fa83e707440f9445588721152228c43908a140b632b902c9e3f01e478f4f3588723cd282bc4c308a914ae1e583c506cd0ace0c08024846318ec0ff8f8304610ab615683bd0565147e021843b0c563dd422a852b0a3e40a282ac6cd0cc5414e05080f086db123421d854306d93d2e3138f4a9df3103477c47b98f720edc42b88049fd30c940b547dd90121f727c2c1ff1ea20ae47c247218df214cc1ac87209f0f07fc15c86cd1f0d3d5e31c8fe8903b18e43bc47ab8b623d5a390c17f0e4220743d5505181123e0e7c18666a09f183c31c8fbaa09b1ce4216504b8b12153a353c5ab0d4d412628a9047909e20ce4498832a08b081c13950438dfe164c095850e889710c4225504183fe08c2809c1ff0c76404a81fc6391041090e03a820706c6090a81ec63908bd40ee36a86689fd707fc7f550398c764002054c0a90b2540de30786350d9a199281ac6830d413ece3cb8fb30cc940ce7d98796a0631b44332502f9f1601fa7a6c0771e99147628e8592a05b10ec03b854d08d91ea603087a88c8b015c322437d882a0df2815c1b3065e3d8a435c89110d540a625485928e1b185c289870c9ec70d447b180888f3f223c3cf4fb9852a184c25a8fb8a04f1acc3ee880910ed400e3109002a04b1f743868809110d400e29390029003225c40083b6a00307fc80050238c3a1a0c36c86a4a0430d3c802501f838200fc04e501d8cfa02727fec0651ffa4012322c64501121be4390881d0fb9406e395836aa03301940448ffd9ffa1f7222bc43908ad209607887a110491fa62d481e28fa71fa43e95017877a0b4280ac40706ca0eec21247a7911e)) (q (ReplayFast.packedGroup 6 0x24b61fc841a9257074c0ea892b125a0092631c3bf07a20abc90281d303aa34bc646802518c6360426a8d990c8e30cc1028d11052200cc2f9920d08aa11bc4568f8101323002906cc33040a3444148920989d222b2631cd2f040a344461991250f8e3bac63184d51b31318e323806518c532361df83d1055e48146978c33087210ec6c08d99006a191c0328c8d1a220a4430d8f6b0f8e3bac631d00109ba318a646cd2f0876366432384391b0200d42f88227191a36b41318c0108e63e02646cd2f087636640328647087236042388c8d2412209c22f520980ca191c0ea81d10fb640e41178c63056a36fe08b810e991b10e46c0843b1b3211c432f8d2f00ca00d46008275066e0ce40418c8d1b7e1e3c40c907ea40b074c0ea8207004a10e421d9205186636046cc803524123444124824b180236b423b920b8c723e02904c4391b0200d41489203a41236b421c8d810c3600d421d8d9904ae30042399202a41322bc21d8d9908723604238884112521f3c04c87951802481e02c8082a40b16042c88439099647fc1498938a407016488d52019e62218433151ff887610e48ff8295125a12d46828d79115e09241258bf51afa11d4368892909fe24c28ffc1d3039e30ac6168c1f0c26091c124824b18522f5c617802f08ee016436886390cca218443388190f2a112c0428511035606cc0b38c14a3fb30dc619860b077e0f441578c2503a60f1c0ea8c2305a60ae448e8293183e081479f8025185610ec616806508e2224248ec1d303aa247448c8024a3f70a4c60f51f983aa074c79f8c2b0c6a081c8fb8025087630b4238824911162f5a8fbc1d503a63cfc61580270082012c5eb8c1508ee1994433879523ee06cc1238c28a3ef02148918059182647d626b8c2ca3e702ec0ee51f184660e3c13a51ef8b36451a8f6c193033200928f5c5b10396166c3f851e9847609c28e4c33d2391479e14182d6a3cb103c2e0819b0ae5478e207818903e547862e0818b03e9477e2e0818b0ae54776207819703e5476e41e85caa3b31ef42e751d78c5614b422b91d581b207a28e9c1ef23a31ef42e551cd85ea47328e7cedf1dc610148d481ef0d5a03ac270504b8b7e412c27040878dba021a8e6c23305a91466282851883e310140f85187812e0c348c351cb877a470a8e0c3dd05be47028b2c3bd077208d48b251c98c5a089a8e3c23504d90b662df846909c10b5616c83c505a947160ab87e8a3470fbc8d151c382061af417d82d6a38309ec14d51bf84660daa8dec233237714ac16951b98b4a3bd28dbc89b0ebd46d606981e28ee70c2c3b951b3874246ba8d8c50d025946be1858fde90f3102443c51ad87ce0e5c21451ab8d5e46a620285b90ec1469e25780aca34b102417b8424a34705540f04f0d88123c328d0c7010a1d45561709154a33f0f9c214488d911a1d8a0f8cee103e13cae0758f2aa33b10248cdc399085144d61d19134a3330fac8a451978ede45228cac10305ad464e1f58428a3230c2c216518f81a63c628c6c2f10855462e20482f908553c3617b8f0ca31309ec170829aa30f0e9c33c82768a7305c429c40f7895e03da34cc69d0d32181a8c2c3fb0ebd429620390a4a307040c168514f8ede453a8c0c83b0a7145fe1c48424a2fb0c142165177819e45da8bdc217067d45e63578760a2ef030c01240f781ee02b28bac2ff042e09b28b9c319068545c63138456a2df08e41b2516d8fee0d728b5c88d0ebd45a63fa87c0a2c70fc48b151678a1204b28b2c0fb05a1458e2d29130a2c305541a1515f842e0d0289fc3e905d644fa8aec30522b71dbc8acc3a50859455e0ad8342a2ab1abc36b512b8bde44aa8a9c76f085545463b8914f873210b28a6c10309711b5e36b8760a2971f9c1615149880e0e342145139882244e28a3c13703b545161e582aaa2870f14155514182c2107a89fc409085544f620482d6a2771694839459d8e3e1d7a0efc3e10b3a02ec0a081dea27303fc8105137874244d6184842ca26703fc16b483b9076227a898c0d103cd44be15482810d4144b60269050a25717f43504ed7880e0e0476b5129880a07c43af912782e21c641b44e4b84660b426fac5a51e2d376e2d281e69bb3392c6ed806500c637626edce4b1bea01846ed4e4b80aa015c02c8e4aa24b186c863506d891e41b27a1d0d3065a3d0a891c05300fd44860d990c5223f1f240004ee980de3ba288ec647045d446e7c490c6a23300b47c490fea0ff144c83f5117805e3b2a88ac62f0922215a889c63b0ccd4446050822b0fbf03bc0bc877a857b1844016863b00a61e3c3c68f311dd6210410a885520c2410418a83e1057a0afc40087df0535443e195820ea1d318bc874510d8c320cc403f87c904293fa630d8fe8a21717047735109882a0dfa883c8390a6944160248452a0f711fc83d51038c1a440601581b31d9543fe30890c6a1fb18bc0278458a1f7101c78650f98c7211d401690f78c22439a87ac02f010943ce3628668a1e3164c094850ea13b184431a86cd213a431a877c02921db014c04150eb8a8a11fc7dc50e9809e115a873cfb3010515062a0853d0b2505160a282149ff31e547fc50e588fa215a871c1ad01094386293877ca1bf148428d84d109b6164a86ec6210926215a296c04d0a59215e0248856a1b7186486350d98c423df27f5c6411fd5) (ReplayFast.packedGroup 6 0x1d2c6bb4921877e0a541e882af078e1d2c3a88da9084e24846b246d38da62cea490c6d310bb1054591437d852a19ec1df83d1055e074c0ea837d10923cfc025821d04c21d1c2c0859109962cbc25a8d611b12320c1978b10909301f4358c75104d90df622686490cf6003c00883cd0b1a092c26e903b10921134324867b189602841be86bf1e4d0df614a802706961ac43c787930f321ff405f84b51a0a013463b864f06f60df41978d1b0e82345a424c24b04aa340240dc4b510351e462898331161911361e8844d056a19ec1df82af0f22009c42e86c910922f5c0218041185647ec60f861305ce3dac431cf310fd52126364829505ce1fac4358f311092084c431804f00862f9a431cbf50082341242ec5910b0230dc60282950086132c6c287ef896a02444f6479187a20f1c22682d305ae0ad433d80270f2247ec42e86151ed61f2c3f682e70da21b243698db10e9637323c8c3d1078e113416982d70cf6012c0ea81d31e7e0ad401381d11242218c364879113220a5417387eb0fde21ac3ca884900fe320c0d581ad036632ac6b08a8d86c23f624c8cc2b08e647d23c8c6c903aa074c79f80830f1e1e343c888191eda1fb4173829518563054309907f187647e43a38c2e90c70ad461b8d85052a092c6d886d108ee218a490c1d503a63cfc02c91f51242135c6ce49218d920a5417387eb10d6212426b8d7890bb009c2c885870b0216348fd8c1f1a2a1b2417387eb0fde21ac3ca88491a0a013463b864f10ba01fa327c1d303a206ac0d981ad1a02327c1b0819e889b11343278cc2917b16cc8e946b1804e16442c385810b1a1ac4041805900aa41a47a68c9e8d63009c2c885870b021634358912300fe312c42ec05909ae41a2358c1b3036231dc64f804d1e9a34142398d088d2340cc041464f8c9e1134674867f23f61b2430a82130f9621b4348464f917a0efc1e882af0cf6113467491fb0b02161c2c8858d10ba009c60f8bd70c2a3dac3e38eeb0c9e308c339c0571fd5193e33f86c9183e18540138f6b1e6221843e387a703fa003c00883bf079a2644617864f04aa30a43588c2b0862248442d86f70c0e187c3398c3b06820cb458749218c7a18fc61e864b18591ac66148c1f03fa003c00883bf079a01343108c15067e181c19586f712422bec358885a932318d4332846f08ee11d46158c2d009a43ac7dc8f1f182a3064298834b00aa06b480848bd917a306a4aac1d503a236fa45ec5810b2219ec02184cb077e0f44157844d19d21b248fd81d503a222f410987cb10da1fb4424892b1b7e315a495c2bb05cd22f602181d503a2341425a8aff057602440878c4a889b33a42c0859103aa074c79f84cb0cf60efc1e882af0d92012c02081d503a63cfc013821d117a0a542268bf5190624ac69182b90c82015c17387d3045d24ae0ea81d31e7e091c1258d611afa06cc31a886f111e40cc000486f878e0f3423784751af23c7c7dc865b1e5e150c1b4444d852a073c25a861310922bfc5468b0b10de0ae47998449089a050463d8bdd049611dc64548bd8d9219fc02081d503a63cfc6158bd70c2622f4611824b185e18d48fb48bd8572190402b9027045d19ee1df83d1055e16440e983c70b0207546318991040a083479f88bd004a132c21d892b18020a548ff8c37185630b461191fd05a61b2415c8c2f12aa098c33d8bd708e6251a600c43b0b02164426583d1039e0f1c6198dbb1b02366460082d31a5e0ae44a780bb11d5300631f80350492092c6008dad08e6016404186cd2066417a495cce5077e0f4415785810b2207540e989911e7e132c1028025117a083463183c723fe0b4c49592049323318c1df83d1055e074c1e381d51322481c8fd8d1105a6081c49c80249a2347ec0e981d5123a48144958dbb1a220ae40198d2f040e480c012492b923a24ac25a92090b22074c2c381d51fca081c012920d88761382904c1d303aa074408784f509de483401285f3125e1154904520d887224c4904c6c91b09481648e81d303aa07446198c370d920ae415d8c231826081c087802509ea24c28fdd20523f630ca903c99118c60efc1e882af0b22074c1e3858103aa132c21c8025040e0b4c6468fe5123a48149068c32a40b0a4414a8d109fcb3f9415d82b71a653f962c885870b02163462682b91e7132360ea81d11919264663183bf07a20abc2c881d3078e16040ea81d11a9e30946a98cfd13220a5c2658439004a081c1698d1d123a0b046288c8d89d2043a631c3bf07a20abc2c881d30b0207546318d4f184a22f467e82971322132c21c92090049264667e829703a6075449584b51a8610e401282070be6115424a849304e122f66128d4f0b22074c2c081d5040a3cfc01284cb1a8610ec25a8613006a351c45e8c8d1322112404c881f17de1e5c9034c8d88e211cc6a5826317dd318e1df83d1055e16440e983c70b0207549028c6309ba0b4464682051e7e0094265843b241e308c6098c2b185a01747f2847108e630bc1318bd6a41f0a54907891c991b0f1c1df83d1055e481426e82d118c616440e9858103aa483414a8c8d123a009421c84cb241f24ac25a8d23056e315a906cc231826307c15b8293123932361e383bf07a20abc90284dd05a2318c14a8c8d24120a542f9892b096a22b427784f508aa24bc3688d7c991b18042fd86df0d85))) (q (q (ReplayFast.packedGroup 6 0x353a05ec8a319d2135c05e86cd1a0a1fac62b40bd8d9a135c1df83cd0c4e2484260804d08a214941a380bd18ee31043f5c29121fe218c49540bd8d9a0f441e384d705ae00a40e780bd0522312c05080530576245c05d8b3d0fd604dc4454917939213d454e47eb817604cc4a4894d0ef502f636680290fd61e6479890ff1896028402982bb017a245c48d8afb02661dea3f5c0290f1e1fac3c8892b05ce310c8758fe4914716442c385810b1a41a44518d9c932321bc6668bd7180a2f9c451c6cd0c6a184490090fe90df05b466683d103a60f1c0ea8f3f10de2f5c6028bf50d9a11c45fc84d717b20b5c15d81d503a6081421d8025039e228c5008a9d04322c1405d84e916b5228e0ea81d3040a10ec01281cf09ea139c4e489fd043202ec4f2486f83aa074c79f8ccd07a20f1c23b8475185636146bc863509ae0b5c62b80a100a62224691824710dd222e3c7807e82db33345f18ab5111600a40b689912416228a4c8c16d17c6333455a888b03aa074c79f82051a7e10ec012804b07a20f1c26b8f2513221e343ca8eeb0f4e219c2428c9518ca014c42a8d330cb63ee4797853118c53256366903716ae0aec62b4c6398ca324465c8855024a06b4699817f06963c9a594c05300aa3cbc6214991805200048778083035601545968c42914700a40ea81d31e7e07446ce8d79206e183c430886710321e542258001010614440d5805700aa318c6938caf190e067c0d9899082db2f8c55a888b005207540e98f3f026218a41028d3f039e1a0c5948c9f0862183c26e84d518b6028402990ef0f1e20643cc844b0892144425886a50516086410b80bd004a05b464381350282228c3bd4b2997c62ad46b8888b83aa074c79f8c2b11162ca461b488b83aa074c79f8c2b005e183c66686cd0c6a40dc6ad885f185a3db44454b29805e325255acccd17c62ad43668b29183e30dc0168c9589aa482c6164bbd8c4e3252594cccd156a1b345f180291b3213546744ab59a7e33345f181311b7600a468b8d81077e0f4415481cf09aa12146978ab5165202ec2748bbc9a2f18e402c8d5701061e54433866520be18243068d051a2e373624884c11b7f14942284dbb983e18440168d5b185a18e402c8fee9ab7135461b86350cca40cc6ad4dad965a32aa6ccd20b1b03197c2c885870b0216348349119213a015c02980551b3a349c62d8caf21520d8413b4d779af2355c6824d5b8002020c0d580551a9f2cb460c4d3f97c634fc09886dd0d8a33342c885870b0216346a78d5b1ae241a484e8d9c9ae300a49054d5b983e30b46abc05921f1353e09886dd199a074c0ea8f3f1a9e30ac61b8c2d005e40dc02c86909a9f07540e98f3f0d8a355c6c28d9d0c72353a6abc02903aa074c79f86c50c6a353c7c08d789a9f00a482f88670f2a020c02c8cdc9a7f04c436e84f51a5f135c2428ccd07a20efc1e383cd05ae27ec7f2865b1e4e3ee4797854306d2091c1c482a914220b7c4f54d1180ca2242652c0a100bd327e26a8d78992b13040434c7b9e6e2c9a631c1d3039e012c0b34c338d063e3a600c205040e09ba5a4c627103d2cb60e981d10a8a0682593c6370ccd2c360e981d50c063f02490c6270922207e26084548cf7074c0ea900e896b1b9c26085ec826319ec0988d4f184a12d46a1804f009a31fc02180271242352c67e82130f9e1e545f78b0d103e351c02c84750105207e797881e961b352c67e82131e62218430a8bef0c662c3423a8d4709aa354c591c6c70cc52c3667e8bef03a607443f781ab035a47a40cf8ca49243013c612804d077e0f441578cfd1a9e0a5c63f83bf079a1d1c6ab834706622c4240fc7911949205e3e4807e8fdf447c10944b5826230946a7867b0b2216042208613096a132c3f7829719fa01045f780271242112440b881f1dd61e5c0258c7f00822fbc0e981d1000206ac0d681b3194a34fc7ec81a1048e0d2c2a28d1d200a351a490c3d1078e0f3423b84731a96351c26a864b1e9a135c130824b1e4a354c6ad836f18a234fc68e82c106a22d223f7c5810b2211042658131184a353c25a83bf07a20abc5974131826233923c8c055035a01fa226c39b067d0df605080be82630efc1e882af0cf611340988be306fa010c66b85810b22010c26582950fdd13fe66e847119c10df60138bd70086010401f8c2b23f6307c1be8c2f0e8e305460f8c2b077e16041e6858d18760d1c297879086fb184c36888411e62218426a8c2d08e218e433241319836113433d8027077e0f44157837d09fe04c440d84dd18bd206e02c86d10c1611d431c90e6826301642198295004e0284490881b1afa013c0268d0d191607f410987c70f961f3c3bb879b0f2a02f4098807e903711cc40d49218da2182c23a86391f6643ba27fc02709aa0a546ca86d112421e3c3ea87eb05ce0ad427f804d190e137462d90392246349c0d681b30caa3c9c657899186c2359227fc5910b02132c6bc84b508ee27b459684ff164d2486305859103a6161c2c0858d03aa2064798821320d23cfc6bc84b508ee1122369c79500010df61be8615218e1f3c3ca844d0cf6009c26a86d3223643bc02c84dd18b51b4e36f83bf0e8e185486387cf0f2a0a5401383d1055e248402c847300fe1b4c6c4804d192a1d440d98d708da71b7c3698751077e08341e6834113222bfe1968b109323) (ReplayFast.packedGroup 6 0x39402382aa914f074c0ea820700f20092431c61b00763e247b5480f836200023e9c057010503be0ff879f1dd608bc11580ef0bca05e43bb469b8b7207ba33dc60b0cc913fe772841a882f352c23a8d4685cf203420b41318fc6203a05ec1d3039e3fd204dd0ff012b218c1734035817a00d404c8095199a0f440e983bf03aa026c012820505523034456409b817a00d42448131103e026c04c84a108de33341e883bf039e229c4558c1b19ae338466e860f09fe0aa447580bb115d13fe1df83c70492097c663842519a2019445b8377046100d609880bd103e0f441df83c70fa600d4154821b0432085c34d820504c6097c33d8b0d0c0e10ec2128d1703a6075445c89671306334404b837911b100d63e98131017a33340e981d5006a081431480410492098c11380250876207c0e981d509fe345c45c44ff87a20f1c08b84fd188e0b4476c8d17198e0adc57e4035826202f440f8cd7199a02f4098881f0fa6306c48e84b107a20f1c01a8cc3052244943e5879b06fa13fa48ec4b111d7330c66b803b0c362ff489244ff988e255426e84d705a6095c27f48e9884a28023e9c131077e0f4405e87d300820aa44748087103e33341e38c1b19d223ac16b82d309ae095c68b891c91d70104661829112aa311c15d8c4091d304c405e87d30082333430e88e90dba23ac48ecce11836330c84e8ce891d704c447486dd077e02f43e980410c3a0f44154881f199a0f1c68b84d71e4a306c6618ce9188e0a4415d8c9491d304c41df83d1017a1f4c0208bd88fa7074c0ea87d30be217cc01247d3826202f41e881d3077e075447480250bfe1f4c373826317e91f4e60d81d503a623a401285ff087604c405e881f199a0efc1e387d3010e1a9437488eb04a60924213891d169e32341488d0d1a02346c23884151305247664f892691d70f440e783c705a625547f288eb123a02ec4a747d3983607540e988e9004a10ec09880bd103e33342c883d1077e161c1e3828b0552092412f89470fa635e4691863900ca30ac40f8d2309ba430462b4947887634ac6ca864700ca251c26e90c118bd251e21d859107a2161c1e38c2a8fa710ec1e883c712960b4c4aa8fe5128e11c46938c5b1b3a40e436687d31255252e21d83d1078e1b7426e82d1129611c46938c5b0c7643224a5c3bf078e26544a382e3084a260a474c131017a207c66683d1077e073c1e38205040e180415486a5010e1b9c37482d312aa3f9448e894311d2252c5a780bb185e30dc61f84710eb230b41b68c3c903f189c0218495103d345e27f8cd698570b4c4aa84e097fb3c542244b4f97fa30aa0c7c393031e2d3a64fccf5082a3342606cc0d18353256620891c991b16442c385810b1a30b4148906898d3317c15b8d2a988733e415b8c4a988302444f24c1f83a6075421c8043004930361488cc2980b18043544bfd852234125fcc3d1078e07540e8810f09be0b4a5fac2a90d49205e40b910e97d70e6c1364bdd8052020a5ecc2a90bd92d6e78f8b4f8e560da2325cf1f04aa0f1c1e6864b1e9a0da258ec0831f163faa57fc057205e3faa25ac1d3039e012c19b81c302c902f605e84b519c121be2488dbe896b2bfc1e8886f077e12d41548b1d169d2cf66118d331a4e32946264b1d840a074c0ea843b1e592bfe0ea81d3077e0f4425a82a9040a04c4373861d10de0f1c12582d3191a086401285ff0d41144e014802f185512d64378131096a144c59e84e3199a0f441e38aff05a60b5c12584d712ea09545ad874b17ae26446618c1b19ea0a4420a8b1c97af335c2398cdc96b70efc1e3842495ff2bfc1df83c71f4d2d3e2c8858709c12bfe59e8c8d02621b9c6668123140328044f989e905c2285a4f9c2df05c627ca500c9e515fe280259ec1310dce17b257fc2e513f12bf657e8b5705ca2d3a57dcda11b8e40346344ab58c7e3e024c8cc291aca358468080590c36446a444c4ef021d144e4378c0517ae04c43738ccd07a20f1c2f6851317d60b4c3208c8d21922f6242ec05d1111144e666886f026218743738bd70bda1a8c0ea81d30c0217fc0128513180a09545eb8ccd04962f9c148874110b9185e7b380be8a27144c12a824b17e230241df83cd17ce0d041488afe8a272fd46048617180a0f441df83c70b020f342c68beb05a60ae46468bd900ba2644025826117ba14bc1a1851317e126465f58be7218e3bb47f545138a260cbc59f494d870e0d0a42ecbf1077e0f1c60884270d9e2172437c1310d061b74437894d0c3a1a8a4bac02d0052307a4a6c0bd19c1246e239891a9293012c8e4486f817a21bc670491b89aa3652437cccd017a04c434183bf07a20aa443781d503a6081410c8025111719f44cc486f83aa074c79f8205077e0f1c1e6858d09aa21bc5fe8649049609843a5873d20762fac5f88367084e30440b68c0c90df08141df83c7079a163443784731b2a192412582610e961cf481d8d271aca0d9c2138da902da3692437c205077e0f1c1e6858d1afa192412582610e961cf481d8d231ac20d9c2138d911b1a05b61a8841512e902f609883d103a60efc0ea816d017a1fac79f82a917791fae26a87eb08ee11d464f47eb97f211c45fa40bd82da11bc666813107a20efc43782a9132211dc23a80bd183e30ac616802d0c4e1304896845109ae30542928c131876014c88681ab035a)) (q (ReplayFast.packedGroup 6 0xa9c31d8c571a0a211c0168eed1081033e001807b19ca11bc7a5896700fa073c0ea8d7d08e6365421d84c70392229c06741c988e63654017846f07a20f1c00480451236322c6d884d718be0b5c02981c900fe2bfc3c68d2b0f4e196c7dc8f1f1e5e14c41a59011196507260d581ad165a32ca02fc205008e0092001cce100f601f4672800308760724013802f005a00ac453864f00bd072600184d500f6000c19b843b0392229c0248045008e350c6c286cd082d072603d8003066e0724672864f1a46189402b82bd0105193e31390e4857b350c7f286a48393339426380af0392073c0ea800900a201e403980e7054e260c68280831a460af462b4337800601ec67281cf03aa110419b864f0012014403984c709aa039c14582a70106218c67e8c430d49193e00184d5066e183c2208003087601ec03e864f1a3a015c37e804704e11bf667284c703a6073c0ea802501ce0814145886319f9193e3128fe50c9e014c04186a58f1a1e54775886720c22552327cc4d0c9e015c4484625822a2fe219bc07b000610ec4538047008a183c312833718fe40dc26a8c90866f000c21d88a700f60114023860f0c4a1a943c7878d10323cc477587a70896135403c843b114e011c3078337008a01f41e881cf078e1bf416b8f1f04ee0e3c1b0873519fa0854242814114551cd632d8b2900f240dc63184850a623ee237ec45b01d6193c81b8f228d4b10ec4538045008e183c312865b0106014c59484df0c9e40dc666464f8b22161c2c0858d09ae3ce2312c00910c2219c40c8f310f2a112c041800100aa06ac19b8b2d18dd0cde19b864e882f07446828c830c22361431a866510c2219c79887951eca00043c88d6103562a34655433782760852067c0e7054e09c202fcd05190618a41538227066e09d2001c07b19ca000c02f8027005e00b401580cf059f132466b40cf839e075407382a71a0a31dc313852708b1017e02f920b19ca073c0ea84c7123a04540738c5b05160a9c0298d0901061f24420405f99ca1a0c06784c700bd033e02380090516033c1678f311082330a167c2cf104640f466e42cf83aa074402c805700a6349c62d82cf021d017e02380450092074402f878f0106000402c805700aa06ac6bc8c871a12349c657860f22422a346b2405f99ca3cc402f8c831aee34143628611042a1a9419886251b11017e40c860f2416321c684912120fe35943a48da0800701ec0e981cf03a2105c10386fd0006482c6ce86350d9a017c81b860f10c2219c40c87950896020c000851100a201540d58caf033e0d846b281b31ff6321a02fcce503a607546bc843900920094410805121ed000e1038ce503a6073c0ea8027000600bc01688a30d9a208402f873500e2009421c8d77129f0a9c07748218b22073c2c385810b1a075483488211af1228e0e781d51b0a208468a4735839e075462b882118951bf603d8ce5039e07544ca80271145105e03d8ce5039e075420b863b0dfa351c39a8f81114700bc0168d4319fa208626482a701cd1bf637e84168e6b009c7c046fd99d218ec02b8f84882f01ec67281cf03aa34746938d330d9a355c67c82a7008e03be26380e680f7339401a80ef00f601c445184170dfa308c69390d11a651bf601a807b00e2228c67280ef082e208403780510c76253c0148c25185a306437e8c371a223e343068c290e6a30ea4a7c63b006a0144041878d1dd641844a782b91f02351a4a7c63b1f023672410c03500a2352c6178d2b1b6200a458e4417806a002420b8821161a3652410c4751041228e26e807a8dfb30bc60c8c23187a11d4422407b81de00d40288ce50dfa01ec6ca8d4718b630b4050882121de1e34775879f2072349c07882b50576367432a8974904311bc23b894b1af101ee01a805100f611d431c90cf0c7211d46098821129d01ee01a8051001233946a58c2f18be00a458680830f1a3bac03d8cb300ea34ac323884680f733946a58c5f185e00d40048b0d194a36c4077807d02e201ec32a88a3056a25d636e8fc8914733940048b0d00a200a4041878d0f3e414a37ec0ef006a01446728975082e020c3c78f310dfa228a59ec23505a1228e6ca8d47191a210468446fd92ea33940778417241600d403e8271047a01d4028897519ca03bc20b80830f1a3db43c78f31002e352c6868c2f18be32cc892911b194a190c6be86191b6236dc37e8db4882f3e4401a8009082e2c346ca8c2d08ee35e45de88a2961b11d423989211af92bf6625900d1a29265620b8d471a96354c31a8f8081df00d403e807901de09c24c1c47d1691259e6a584771a8521563208feb045e0b0462840ef806a01cc03c807700a201f4672827509aa12d40778d531a8634746288d4b184a11dc86540ef81de21546328c5f189a41e462b4855929e1e343ca8eeb10ce255442a90d71b6125566958d33206e348a25ac47d129503be672846f1296144c4aa80ef08ee348c65584b510aa320c3ed87950f2103be4aa8513185e32cc6958c6901dd255662f847718ad03be05080ef0f1a12d43c88c8a929f43bc60d494b89823cd24a3cb3d1a3902f602680bc8f0b1e1438649278592138248ec4c71f4123ae0e981d50bfe180401241458c320cc40a248d9856e06c41a791231f1608aa45cc7c91ec921be315886e916f3bb47b548ab87a20efc0e781d501c2) (ReplayFast.packedGroup 6 0x5f42db81ec981b0fb40b080dd03d1302610f827697fb0c043ee4bf98c0e1ca4120836697eb0f2c15847298e4a1ca43034bf1825e0c4c1a146b58d6a1ae430345238632148a5f7c3ef083d1aee10b82768d6f1adc35d860697cf100c8aa48d980ae236233dc63b0cf52f6630d90ba96ef11c482746a780161a9a4a1c7151285246e315891a96af100c8bc48a78b5e3bea312c8a70c492c9e3068b268b0f18642c3479180561e425a7c3ef22c12d261f19146967b0fb48af4b2d806e443a594c05d20010c5e1018316894f10d42534b1d835e3f4a586c3e5128d25062dc89408b3b0ffc2ce4aff8076435257ec06522392bee03b8b2c951b0bcc8b24a2b807241fa4fdc3f12261272e2d49140937f013483d499580ee43aa321c0630c8526462059020902b073c40a497587d607920fdc5c303f5229e21d88a68937126c83b496780f23ee24aac04f1f95253e20591de929b16642e649478b4247ca4a2c41f03ce02940a74943863205844a64941880a1d7a48ec2331f8516762da859c923711442d591d6922f16e47718edf03da0d4c3af41fb882204340fd48eb8ed616c42e548e981a2468a451c0d32389024618386790121218e0b985d090ab16bc2cd85ca8ebb066c83745759eb207b21aacedf0ec21d742ba8355100121262db817503d912e62d987670b9a1eac42686ad1dc612e407581ee908f170c410c1011dcd1fae2e58f550ebd1f7e2068e4a8f4f0fb43d347dd87da0e7410b87a7a28a457a3cfc0711f611cd62d581e6812303441f88217073a3c0413b83cb0116024419f814d1f3d1bf62548f408db300b43088eca8c9f015c83045a790323cc47f4448fa0da16fc24786211eea41dc2d385072051192e01d861b0895189631084811efa01e422b8f870b23169c2548fb68b1b01a409381b90349017e0e981d500bd161e19882148b03189c6e6451384b20d0a24ec34f0461112626086a0866f186c19b42cf8c3600ec16740038892000c0368513006a127467240cf81aa1a82040d0650139000e0018be30a26033c0408ce507a20f1c40f849d006a01ac03382d10b0e1604666458780ce311a2c0c06b1a2e331c15b808b13f5144e004803d0069105e032864e866f00ec20b42cfa0fe0cc485c40cf8006127c5f1408180060efc1e383cd0102092c3a3825704aa1d2c1a08bef18122f9c6088bf1084e0cb420a8b7481030b3c672861d019e1a0c04040cf859e000c1e883c705a60cdc067844900ce3f94289858101160f441df89e504c60aa22c0c3bf078e0a2c045826b11d1144e67280cf0012112424ec11d123911260018be2826700ec30d8f6a819f00d4067803d0265033e6728035059e187406743378b22161c5f786250b22161c03384e0859f1b9c67242a78d3e0382067c8eb0e69020622487350069000e6728081054e033c001833717ad033e0018ccd0876020445380cf006a01cc67283c707a20b4424e8fe500fa0efc1e3874b0ea2109c0918c9f13f1033e672843b0102229c001807d039e075426380cf01cd0a9e666808119ca000c1e881d3039e0f1c0ea86e7066e1e9c167843b114e121c26b82d109aa3f944a18b57004a014403b8513098e039c14582a70df9144e1e383d105a23f944a08945079a020c3c7878d1dd61e7c28988550d9e308c6268ca11a76192c3a68365168d144e2c885870b02163461b8d331e72444465c42cf859e337224ec64d0d061b6436142cf80061274014802b059e144c8018c14859f12740168cc319ca020424e802f039e075415382cf01cd1e9e016802f039e075419b8513129e341224ec0590102000c67281cf03aa12743d38337098e247408a80e705160a9c041878d1eda2bf44318c57201a36123d3c49d19ca000c30e86830db21cd626386a08dfb335c4318cc28d4b00647cc464b81421f7a24ecce5000600d4224805901061e347758ccd01020cdc24e864b00b2020c3c68f6d04962bf43c78f3108b609544c890d30e8e2bea325c45b128e3f9488e449d80b2020c3c68eeb006a01c46748feb198d11261e883c70d061b6432486c309ba2cf220bc4491e2a3daa19bc4931691033e3a882a704d902066668009006a011c0228049004e000c067864b082e1a9424e8255066e016439a87a70366020404286fd0f1a3db457e40819b0a020462b47a7801200d40228027156a324239acab51ad91bf615e81b31fc61f3a19bcd79190e342419b8d64893b339400180cf0c96105c3528009006a011c02283bf079a07540e886e7098e045424e87470a06043c3a8874b068e15a41198cf519a233a43678b768d4b002401a804917ad105e67280030012105c01a464b8c96000a327c6470fb9192e0048035008e2122312c4e107a20f1c169803503aa074408a810e819f000c03e80cf045204ca20bc61d0d061b6435080db0d45033e001800907a20f1c0678cc6866f186c89042bd8c3643120e4c1c9137e04e44e541c9828204ec4de4133801200d402386b0819f3c94325407b8f8e1e9c0bf400380fa33941e881cf078e01ec001846f1e96259c067847508ee131c6bc81c90012009c02280470fd6320c6828d8509ae0b5c30886cd18ae014c15d8917057a01fc57f878f0f1a348c79887a70cb63ee478f82151e5e14c41a5813302fe32aa15ec1ab035a36b20e4c43b19ca073c0ea88a7123a039c69181150516)))) (q (q (q (ReplayFast.packedGroup 6 0x1a9430350ef8c0e004411350eb872208cc29587de99570e7465550e781ae435e0a981e08d4b1a9400f810e9f630ff47d84fd383063f4a659c5c31965435638a9156a1a30e548cf4c438b82310a617c3f1185d433e20590b09e670ffc7994fc5881a3f1200dc31f0035066e0cd81faa07740ec5c050cb9f0a350a6cccc5f1b3200927b9c6571ee533f63e087f519f9432613d83e10f01424e1f5909299fb0c541ba8cfca18b127c80f401b87222472005c00b003605aa648c40d046610142dc891d19220d9a214c3a3085143062f68ea521772f1c59c868d17a9036e10c80daa1730e441b350a9843609ba853c2a90d0618a4350507f803a005c087435d86ea0d7283dc7b31691036e06d82a8a0f31d9489f4f59880a3d6283bc32106cd41be1748233081a3432834c2e90466103444a448989120272446c3ff111a0d7a80ed01d04d9419638b875286471d5419183d6a0c3006c00680e0a0a73b8c76f8c7e8eb71ab43ad4fa788120fa41748fa6a09f101c8bf4f338b6a3cca81dc373174140ce1bc8da5169140be1bc8bb885870ed418982c2a05300f40704f0f88163c3a813c3e91f4d40460bb8faaa01f05d40db500d88124632803c4071feb0e242134fef88ee199a785c64d0c0d251e1dd83688f6f46243db8946998f08cc78547c3880a16e4178840904660e247f78ff50f861d9444f842707760ef41b38cc705a540061858ffb8eca3eba7fac40d04660bc41c48fef0f86227c4a091a90e321ab48dd4fef87120bc420285b90d3607b407581711fc73f8c3ef4fe986163f963b78fae9fc70f2c48e4fd98d7a4732737ce6f0f693f4e18f891c9f970e242164edd84660bc42058edc85870d9c11482c29f570ffc38f8fab0b393f2611f82d0858f0b1c2954fc59dc63b7c64583cb18fd3f0631182ac9f730f8c2cf814103b53ede1fa841a98ff101463f4c1187fa30427d9c7b303b53ec60be85b706ba45a40f64f9985f210242134f91803a003c070470f808e011419f470b88ce19722eec70f0bba1c2a289c513068d3e3600481669f130d0c02583409f0b004c00480e29efb007c00880de9eeb16e420281ec922f101448b469b880a1a6a7b3cfb50e863c6a7acc41b1dca33e279fc283019241aa112c15d044a0d121add16906b53ce631486a29e671c7c3b14f2b86321c4c3888bf89e471d5c80346c18d7e1b043034197832e0644012435787fe16e44a0835703d9308e3aa8c229e37011402383449e2b15f42578c28826304c477047e38b560fbc3f14ca187de05746504ef79da23b861ee841c9a8f16fc6a34ecb8f8239be3d681b69857272c1f781cf0b5642b440a86a718562fba72ec20504160d02680c707025e14624cfc40f1a0126764ce899f0049322e2dc84051dc63b7c6454e4b867e18b41a14e0d8e32153a6e6c40f06cd371e25784e09b7f0fbc0ae8345008e07826ddc077034934262078d0898270c646094db784de09dc0358f2685371edc14d435588061f941aa4c9f82b2327a162c4030d5e0b126dac40b1dcd36c65e8875d174136b62e18ef085331edc14c4da9873a2cf26d2cf030835368628285758b6e15d26cec27d05d20aaa6c6c59f1b1936660c390669b2b14342a74d918b3e0f7c6c6c13903b53626008802302cd361632a86c299231c640b88c908e47160c382c0c70159142e28587230e221c126c0c699095a181a6bec7650859323620285b9191a46a26bcce6306a23a0a686c4051a1935de18c83649ae315ec0f44d6d8b8635826b2c1771c890a9e15382a89ac315cc0378ee69ab70fb40ae80d703c1354e76f859c9a9f397470682c11cdd352e2bc857d09c1351e25484e09a8700f404e4c0d8b52303269fc8990b3934ee097833e9a67143c2c94d2f8b6e10142ce817d19190cce19983d6995f170c2b98caf1dcd34ae1f6822102ba0cfa693c0690349343613e82d1112a03ac3568d0d0d35348e20482fd1db134767708b569a3711bc3334d1580d6429a686cee1235134260cb916e9a0b16d45ab4d018e56066c1b44cfd82e60d72659c1710ae5037606e8cb2982b16a460a4cf98b723d82670c31918ca3be43aa8ce08d2f0fd41bb841a8d2b069418d8127067d176e34b85db0d29338618c8ef9081a1d5c5fc4cd78b7e259a666c71502b60d12663c7190d5a1d8a65cc0af1967085c18082ac995f060462f4cab8e26087c1a24ca58d3e0ab2142c285095904c609891c08a731c6429c4ca1843a0cfa64fc21d06893256119836699232504646cee103d9322e4a0912703d9321e406841c986f082c61b4c838482225263fd1a91e561a6a0c5c18b03f531de67a8cf71df131be2ca8ef498d31d5c14083d698cb0fb4111871306810d561aa82c28567061c1594c2f81ba30ba631c18122cd317e0858fc498b719e4180821704dd315e0e9831b1ded30fe0848c3e8fc705748ea47b78fc61eda628c2b10dd60aa2626cf1b0d25312e0a6815d0049311e781841c988747b42b94c4187960ef41a04c3f820a009261ec149004930ee21e920c8f0b15cc77e81a48e0b0c7438246878f0a28aa256c4ad0d0d30de18d8024985f16ac0f44c2d846a042416a4c2b829a0092614c41f03ce01140714c2583ce107c0228fb498470c741eb4bf597ea0d1a60dc4ff1ec130661888e74982b05840f449458b522512609c40f07ad272e1f789ca9823) (ReplayFast.packedGroup 6 0x20f42e44c438816310a76ec17307fa459272ec315202136061728ee0999b0bf41f490a4993f0b9420c4c6384f63eb45ab4c5b87c6076a604c4030fd52d3e1c48edc93ab0e7462d46a7839e1a9a143c3df050d26f61c78fd292870e6c64f414b8296318a390c3ef1285161e01b85868d7f0f8c8f742858d7e0a121e8c3d100061a241df82ae8973101425c47138b7244a2295c5b9239d12b6032872083530f7c0d4432383a60c8a18dc5452105029e27a80a685b30f940ee428787ca2c92111c15904420cfa10ec39f199906a66d281dc82a3052485e40a78de61b8405340ab8a4a0d0a053c4e70e861d3c0a883ef1cba36fc4e581a90e9602ac2e284ed0ada16fc2858c3b014e079c2be8d4b05b2119c8ea91a7050e0872053c0ab0b8a06a40a889cb09da15b428586e90e861d3c1f78e5d1b7e1ce43a580a70ada16fc61d850b07de39743d380c7044636048ea8281209601d432e40a78b7e30ec1f78f1501c613840538467095a0876604860682a305443b781a90e721d3c3a1874b01561d942e284e709da1ba42e791bb109a213c77187b306360c6438983ed0dd6087411083430a5616fc2aa8c3b01d23604825452b825e0fb429582af015e07644de89d5139e27143eec3f9109114ae1e2852b215e01d47df47138b9e21643c5884f0f66213477189c313b2470450c91d30ba206bc767431b82a21dbc0d487650dd2139c39c874f0e8602ac3ee85bf0aaa30ec18d8b4f07da1bac10e8223055e088438983cb209603a41a14b4f8b9e213c3d9884d1dc6270c4ec91c1143245a44318d8d14190c6e2df8c3b1f22039478d80e1043a088c3898dc6835315743a787430ede1d2c0a880ab0eca139c0d48319169e44b20d4d12d1dea05545a78d4b038e0c6c03b81a8a25b173c42787b3109a3b8c35d91c113b228642e88ecf02e204bc0e3508380ee11b27d4c65b0c0d3e6e20287aa9b032fd42b6852f0e2505460a88301073a054437786ba8e27142c23382808a5f1c4c2974bf597ea114a297c2230c610a0630382811b0108761f68fa882b716c47af41518dc2056c10e85c30156139c38a85550e961d3c7cd84e10a5e1bcc0a8906700ea09d27cdc74f0e9608742aa815b12ce1bcc13a452f8b1215f48e4852e9cd717ac236415b8ac608720a8c15b02a23f74833421d8de608724f8c3e503b508761ce85c3015619e413b821d13e21d0c773906707860ee41a181bb01d136568a2889e93e30e7433c8277043a09d42e180ab07de1d0c27686e1187636544f884e109ce3c526cacc2d0822479c8ea4bfd87860ee41a049f19e3e1d744b349ed8252059a375c2051b2902ae37080aa82c70fec3d540ab82c60e7405586e50dd61aea055c0ab0e2a2ff40b1c163073a02ac075876509ce1c548968c15237647da4f4c3e71f3522be2cd89d88fbb278c51185099a5e283a0b1c0ab0e2a058c37986e90fb9058e05587150ede272c083810d073a03ac3b284e709da1bcc377917f04ee058c79a85551cd6173c426884f1dbe1ecc4f689d9161a16c445789e913e2317c8c2871f0a12420c0cb89e6982b0fbc60a4c1383a2304a055c0ab060202ac1ce86790d753d9e625841e9e430f7c0ee4d9584120aaa5d4c5990b2e2ea2055c6f3015603ac3b284e709b61bbc8988f211b2a47da790c39f021a041c0858ef122fe09d413b821d1e4e3c842fc91569e4345fc13a82b30bf23c9a6cac39f1ece468a4eec597135502ae273876f09da03ac3b291310cf20e748fa90450de6136c37484d709a209d413b821d043e36540558e6b095a3c844ee82370b8a15b428589150c0d3c862d985cd239e21326cac07109ae136c2e2810d020e15b439c91e51e4e17e401291ed1b2939ae6f08e671cd63c848fec05916ed44b678d8fb4986f0fbc6258c37225947ee3448002a3ef16c42e5884d109e3b8c3d991f6a2af455c0e350bd8a1a42f28fcc3dd07f60b7c20e51f78d3647028facf3508a21df4315834493db27b450951f38c42115a8f4c597176547862cb8a20a2d70f74567435f87fe45ac1af51df9dca3b828ebc5b107f63d7a5fac04f17e91fae2d887ea863b0c6c18e4d338e8a0d1a18ec3cf063a34ca8eac3ef186e0d0c1a082051895474e8b4892ca3a305c48b251cd88024592822c205208947068e089daa2ff08148bf51c99e6a0d128e0c9c5161a2782841c31b210530162f98c04a17b0c6c85e4fa9855a0aac7d483cb0e1d46ee2cd85991575467e2cc8a1ca31b166c2cb8abea3132e3c6088bb6987b011461e517f840e09b28bcc7b3161945be3138450a2d30f7c1ee8a928f7b1ef40f651658b6647440f6516180c212728abc1590292317a5fac3ed009201345fa49dd93ba277a6bbc46d0bee143a4fec06f00e235da4f6c9fd05be27b28aac59915e1451e2cc8bac9cbf0aec15b8e5ea28b20242e64beb842e2faa39ac0d30e6927764ed82df13b945061fb8ee1159d44c62cc8597178544b60f480250af604b2893c5b307f2474a890c3dd13e914d62d7853498ff3b7c771827d05da103463f511f8b5227ea88ec10123c144465868f031dc11f868c487e116ad443e20788468f6f02ec34687b6a1f310140b990f8a1930e8c86448218b86102c41050c9a19210b2886c5a1169143e61ad8cf8a1ef08cc8c150c98612289283fc31521913fd61f58ff499fb0ff467e46a5a0fe)) (q (ReplayFast.packedGroup 6 0x1f643fe85eb04ba026432284ad0d8a0c0433e888f17fe3e543318bf70c16013c4908c02911f02640d8847506f644b419289548cfb02643348bff03620dec0428027864a009c113464597c232d465d8475059a4204660872f197912b6256846f0f4112b65a684ad180e36cc23a8b92895b1abc5d1416d813209d43378205079e0f241b2809904ea188c39e87570eaa0f042c2858b20ae181c21d854f0e8e1d2c33e8427095a1b5438586451ace35240b68daa8c8b223c2398cad1ac6362c2998644911f2fcc5f083510a6625ea385cc0f1b4e11cc6c746d597da34a42398d248d9734846548d67108a35d2256c5850b1610ec2a783cf07920d944bb89930e3e35d469c834f197d0266124825b04be02644478c53095a11bc1b686d520ae43a47bb85270d96359c6948c6119611b2e1b686d50a4e3ddc62783c1079e0d0c3288ffd07920d9439c87270aca109c365885f1dd61c2c6a08d211ade2d1c7f5470b8e16347c6518c7d1a6e34f40d7832f082a292a385c0651086329c7f58cba8d971c2c36586628dab3ff45b48471195a34946b18d4520263bac42f87390e66364c89486d50cc52da67fe8d671a9234a46588d7b2026183c775885f0cc61b5439c8daa8e171d5439687390ca2311433144ad98a6223c04c846f04be096c12483c107921c2c7fe84ad16d2359c6a48d29196235ec809860f1dd6217c33186c50daa36ac633c5d7084a1dd25b4c47119b112b62c2858b0a9e01041e083cf0c5e43a422a8f770a22149c1a18227185e12b46ba8d39197e2aa664c8b1d1ba112b61e083cf06863ff41e4836518aa34846548d67190235cc1ac8533024a12b45b481371551315662a8ca31a5231f469b83530a660cbc5b44c5586a2315465e8c711962183419786f9204a401262acc550a6631866d18b1d191131561a88b9e989318bc4df470b80da10ec629888f013211bc12d824900820f4c2c783cf0b16081426a870b203e04b401284d7015a44546678cf3189233ac66c86371dd61b34307905a8e1701b426a843b079e0f2412f8c53013211bc12d826300820f4c2c783c10b16081404b8117023a10940568025025a1c2c62a46cb9aaa1b2c6af470b8782096c1e4825f084a092413187570eaa081438584f309ea181c3ba862d0ea5315627984f50ada1dd4294875298a70264237825f049201041e483cf18a640b41b381bd0a8a3152629c25b04be0264447846f008231848748f690a4e314a630ccd908e2337a62acf69034616141e481171dcd314e237804107a60f041e7862f08aa3ddc1a1822701aa207c1574c4f8c161834894881f1b81311636a86cd1b9d223e1318ce28133097c12d824904c60f241e78d591dd602646b48d2d1a9a223c65a8c451b2e0db42468db906ce374c18d4c458132098c6ac8249211234b2447c06110860d3c7f58d97045631846d940999ab23db4775825f04b60924629809918ce40e431d888f195231146278cbf06a240141168cb10572137c65d4c4f86da3e5c658488f8c76430c7f38d7506da3e5c6b340998492096c12f8d5918a6223c4308819013218cc31d8c4f1ff90266124825b04be35646298eeb0eaa0264633903920820d2c62a8c6d1abb195c2a6872c98db3db47758feb20820d2c3aa8c6d0e5a19447cb8d9e98db14c42308cde98ab35647758feb04be31b462a8d6f09be42246b34c6d9ab23bac7f58f6d011231b46e584df1f2e369a633c2491991313e1e783c90492097c1b6836708761d5c3aa820520ae181c692862d1a6e28ac63e85450b19026604c836d0492313a04cc2490132313e66f806519912d1e6b380651a410266124825f01323324669835119e502661e783c90492097c1b3825b1ab2314c77583d31aba0b4404c8b4720720ae426a8c66968f313c15d89f789aa34d204ccb47013227da6aec24904be0f3c1e483671e9d314e77583c9079e347c6a09013194e417c1b38d5d06a20224802805d1a92314c7a7c48d0a8a06f47a7505f9eda0db47cb8d489ab3096c124826310be417c6a68d1f0c7642046ac86670c1e3ddc6a2505f90be097c12d824904c6223c67150578eae1d5410284390c5e181a630c2b709be31826e9cd2d06a20f4c1e4865305a636cc15c848d168d223e02087570eaa08146e9843b20ae18bc30386330ca6223c7a889831b79415e21d87570eaa081482b86070c66194c8438f511b0d415e314862d20be18ec6988d370da2415a82fc88f210237026e9c3d3079245148ab8dd309ba0b426e9cffd1ba6359c69084dd20b231527fec6390c7634a26e9c7571ba6194487986c29ba742048c28ffd1b1e374482f86d50e86374a7fec3512226183c7fe8d7aa30b34a47ca8d24a2af01043ab8755040a10e431786070c66223c84084991eee11542608dc0a28b45147a88d9ea28b18e47a8888f1b7a3e5440f8d86989333246679039189144b66cb8d7f08e62ffa894c60f0c1a362a85ec64716523bb4099501185263daa7e9c76b23093e663b783991f313eb6513868d14393e5630784711f993cee1f581e08d0f0cbc3434ecb8d5e1eaa2dec5bd081615ca3ebc1731ec20dd4765479b89523cea0a1c1af024a00e40a1437d96520df43cd87d69f23191c7ca4f8d85260842623cc471d9d29be2d987670b9a3d544a04a2d94de28fc05d8a2c910700547c645dd9106177278dc1d91e2b) (ReplayFast.packedGroup 6 0x158e8459080895b11d480c40ab804e026432f827519a62fb4055849d8a4a118624890e88157019482b809907820f3c605860d092243a4288852717be144c1978955060202ac60780890df24092055c651180e1c2c5c14027a0ae18bc21c80990cbe09d466987570b1e0f542c283c90afe0f3c102802717da2fec7b9865306ce303c60383510e1602641e083cf189211fc5ef90e90a4a302c289832f12aa0c045b540278132197c13a80ab004e366c220c6ed0da9009e0558cd30132197c13a85850c5e081421c857f0eae163c1ea8f7307820f3c624847f21d214942898955054234c40138ea28157026432f82750c5e013c21c87570b1e0f541e085850afe0f3c10280ab1ee6312423f90e908aa1494289895506020bf4272816d8eea1d4a055c60b19a6026432f82750156415c3198d2902da369c220886110d6415c3288d9f0cfe1a3c2588f350ac643f2220d0570c66182c0b68da70ca2176c6cf416d90d23e72055d0570d8a1b540558d291b36015c30586c71b3e19446d3887b08de43a429385251912212c6d140aba0ae18bc21c87570b1e0f542c2857f040a3dcc32980ab1b961b1c75140aba0ae194c0558dbd1a6a182c02b887b08de43a462485251926212c6e440ab88821b1c321847d21d231242928027991e212c6e0400581321d541e483cf06ca05b412e800517e634846b48ca90c7602ac6ba849d095a358c8438461004e359a230c63b00ae217c4338eeb1eda1e54802846102ee1912256c09917e609746b4849d00ae1d5c2c783d50b0a15fc10284390c5e3dcc6b3881d20ae19446b7804f01322fcc12e8d69093a12b43998d72895b18ec30686650d8e24846b5449d88ee11d46b18d670cae415a055c099000a2fcc6908057195205b412e8d6907820f3c7f387db1dd61e5442f849d095a11bc23b84751ac6359c6248955015643a2256cb271ae62524640802b21c512760b6825d000a35a46908ca91fce3bac42f863b01322fcc1508d6b093a11d46b384d50bb635ba24ec60b1a4232a47f38eeb10be1c6431d86cb0cca13543638d6e800b05b412e8005093a12b46968cb500ae3e740d887db0f2a162c6bf802f00fd162e12e8d2d1f3a1f6c3ca81b10b16255419288728b1709746968057053e30c4014807e895b05b4002849d079e0f241b284ad0b161b5433e8ca31a620d4c0d8860b0d8e1f6452b846f08ee34942b290e88cfb162c31b849d1f3a3bac42f85db0daa339a2c5c637093a1b14180858b0cd2198c237847708ea182c32187590cfa1bcc6c9467da1d225541928873036219f2321cd251a5212d4698458b90be21944338eeb0ffa1e547ce8ca300aa0d4c0d8837b0c8a0c944aa8d24895b00140b6849d079e0f241b2858b060212b43718d34895b162c321863700ae3e747848eeb08de11dc23a885f0cc61824256832510e606c43718cba895b1d5c3aa8205095a255487786531b0d162e32186d51086182c65b858b1a61210e31b866310be3bac3ec8f9d108a34d23ecc7d900ae21ea3eccca306a606c45c8856b14ad190e31b86c50daa1f646988ca31a6a182c422866710be3db43218842908b11d4421c4d51a511f6636286d50c6e015c0448eeb10be162c65d8cb71fe211d426a8cb08dab1d5c36a458b80ae02243ed8795036200040d88873064a015c04487db0f2a19142378475095a13546c390e9189214946498b1d1b9112b638c85850b16153c6bd90e90a22149c2928c54893b097404c8bff17da2f8431d849d0fb21c2c603865317f6211429984ac8fb33f9c775885f00c218ec04c8f090cc611bc307860d17ee302c397c52521d11c2e3ab86c50d8e300c36ac2a11e7112767f38eeb10be18ec04c87570eaa081482b8bf70c1e3e543318bfb0876181c3148c030d8e1354603400582da09741e783c906ca02643aa8005093a009c607449d8eaa127469c80278cae009a24ec057093a195c6dc8cbf202606c43ed87950c8a363c000846f21d2149c2928aa88c8b11dc87a449d80ae10ec3ab8755040a415c30386090c8a1b54013849d197d1b563aa86d48c8b1d5432286d5804e36e2322c75508ee363c013c5430e5900160b6825d079e0f241b280990eaa009c82b80050e161b54896872d1ffa14c432286d388ea11dc6bd4645813212b45fd40059bb21b4c0028bff17da42145fb40058da6001432246d38eaa32d465f8cb1195a3ff4396853108c23fb47ca4005869e06c400288432026365a002c7550fb21f6c1a48795000a0214298802f0e5a363a322cd2d194634a469281b10c1e445a013c09902da097431980271a5a2fb46518d291a7211d4322879510ce42043998d368c8b06c423a8000804f02640b6825d004e19446dc8c0f197e369c23a901303621b4c3ed40278c6602646ec816d04ba0f3c1e483650cba009c1a78be1196a32c423a881d0c8919f60d9852718e112b6237809917fe2f8423887a917ee2f7c166c52721d1009e31990411dd6217c3ec87fd0faa21ac2f5825d01321d5c1668645095a0ad417482f50d46009c4478bff180e300c2edc60b1645009e3198099004e2ffc7f88c02804f17ac31981b11de6009c1bd42cd8bd618cc04c8d9719622fec6cf81b106f60c942ed82cd210236ac3978da28bb72fec23784771af6013c4aa892108aa0a2c6cd84b10d8e176a256c63320823bac42f87db0f2a))) (q (q (ReplayFast.packedGroup 6 0x1e5e1f387968f4716ac8da47a19e06076a3cbc31907020d0a1b2c3190702101c1b24779934a24e438b8b0c8e67102c8cd458d88763a642c684711d411c5e41e85ce8e17100c3d546dd99ee33d445d46d58b623f4a369c1391e351b2e00c80111f4200d2348c019002244d404e468f8816442a343c39713d119f62048f7a8cf733347934669861e456a078c8770f4603c232cc2930265195e2bc841e8bb718d42ed4653a08e145a322c98102e605dc487464385e6040c875463384a209745fe8f468c5b1d9c4dd462393761d9c4da460b8f423a02304c4111dcd178e33f8c4c8b1b10ec2c6874b1d3116362c684730e9637cc39e87470ea23ab47558e8304c6095c72d8e631af200ec8028eed21a5163621c874b1d1d162e18c83ed22f5158e10082030f0115361f38f988a271ed441a8516896b0f9c21544ad87f6106a22fc05508bd12767758f6d20fa4102230c6110cc9117e01681b10109112e1f5918a88930fac4a244418c2a40421b1c34b0a62163219ec05920790ce602c802b03660212150c7591d450a7e66f8be508e6336204cc6d317f611c45fb404b99be11d45f240298dd210aa013c5850b1e1382002c869207100060028245048e0004150846f12ce196c1e983c9079e3c9418d8b5a80030a841028005013218a432d8027048e091412580011a9a35046a880291e5e0ce2014c6c709aa3552000c205000a0264314865b0002009c1238f2f00960a7c19c8ca900aa00a481b84d51add0ce633488670f2a203c64e429f8da21b3426a8dbc800333640008005040a0a7a150c00119bd0a7e3178cdf01331d5c3aa843b1f51000604c800117c902ae2a380aa80030004025c0050496338a000c005048a1d5c3aa863908ea000421c862f1f1e012c3ab8ff10cd21b1414f8f51089236f214fc75708923542000c47500b2001412380011ac63e54014c02f0d21000602c8b770052362c00081ab036606c46428cad0a521f42000c4750c72016422f88290f2e0002055c7550cb20d8c396402988ea18e402c82a0800b3324002802781322f92002c0270156001423a80571ead00160028259053e0e74014429f800a1d240558eeb10be009c31d825922523fbc8948d451af6135482a8d868157015c013800504b202ac23b8475073a0a7c0148d44853f3fac0148d7b09aa361a014c955009e0f4c1e080288157009c00282590156333c19c8745053e110443e8d92853f00bc14f4339804e02ac19c833d0883015c0028259004e02ac667885f1fd640e46c38c5909be42246bd433d804e02ac19c88670f2a00bc3e94339a252444a14fc60f0eaa0ce431687170a22112c78991128157001412c8ccf00ae3fac013903920ae02ac42f88670f2a2f7414f8653067a137462e433d804e015c40e80aa853f18bc61c90e52112367a055c0571fd6415c0278027000a098414f80ab0ca224846de40ab853e015c7f5903920ae18bc3ab833d0ca602ac75186dd08910cf682b865d096a36f214fc6d10cf502ae5939057009e197479e84dd0a4a31aa014d11512420aba013c00504c2338a002c027000a338a013c66f040a188c01380ab19a61d5c3aa83c9079e415c30380291a521cf41b38da706a226020f8c9410b7207c2014c02908e6222a014c0290e7a363a014c0291a4902ae0028cd3013208145ff86230cde1d5c3aa860701561cf460740ab97da00a61e483cf0e320d441b38980804f1d5c3aa843b1e15001666980050132197c13a802700522fb45fb8fbb17f602ac02e84d717b508c6023829f02263ed2055c0991f762fec31d87550156217c77580892082303c1a58d5c815702647dd8bfb00ee183c31d85450156303c43d866308de1c2c82e8c068157346c8164029804e026432f8275005201645bb84750c72012c0558668809711d402c881c8053009c04c865f04ea334c0028205009634946bd80570c7600a47ce8eeb10be13546c385db0882360a055cff10d8a1b546c140299af61d546c780290a9a195c81686090e5a11bc1a582308097183c23b804b1032218433391130c6a27dc7fe404b800a334c19e846108ee183c805851101561e5443386672226178c69b804b0d0e31f2055c00519a60cf42308477093a02ac2568d37145631f2256c4770c1e1d5402b82310c8a0d2c0d98d5d191112763078477201614440028cd3067a1184093804b00ae08c4322834b0356337c2a28dba8097049c02587570b1e0f542c2857f040a34a469c843b205a3dcc2b5821f02d5118623b860f07920f3c38c863706ce199c430885f10323bac7ce8d291a6e01dc5158c7d0a8a049c0dd81a4867b11dc30787550c5a118431b866710c2217c43388191dd61e548058f9d0a221c5c19e8c7d03660002230c62d08ee183c3ab858f0eaa0f542c2857f040a118421d86071ee618cc333886110ce20643ca900b0156144419e871688c31ccc6d340ab9a72326402b81b30c8900a63ab858f07aa16142bf8d8f1af610ec7b94027804e02ac23a80590052118424e8d3688c3415c31982a18ef24202014c0ab004e415c04c865f04ea334c25686510e66415c31983c1079e1184289895506020a8414f858b0052182c0d585628c1711d47ff4029805200ac60b458b9b92440c649456388ea158c64b8dc1092206cc3638a6888c3149c23044ad804e02ac23a90570c66334c256849d1ba2) (ReplayFast.packedGroup 6 0x26d42fc84b9002110ee771843b087a233c202852b109216fc4a84227918e004414f89b50b2a166c4fd88fe8073089c01c4623922a257468e869a8c2720844634603880a17fe8ec88488bf3089c4dd45f18ece14a2011c407004516b62d88b568a53100c765401980220fa443c80110bf2006433d44f788120bac44a44ed9cc23a9c1608e0e89970fa443c443f81d613ac4ae82899cbe353a113c011060a3f920cfc0d10551043e09781da8023231c274801080530f946c64011853e26d4008893880470e04857401f85e221f2008c19f09ce067c27684f7044e067c3b78011003e00a42ff85f10d520a240718023053e0fac275843b003210f42b685bf09c2462c0874289861e1b72014c029033e1dbc27585ff0be21aa4144830f0d950a260cf876f053e089c27b8011003e038c0118915136a27742d985cd109a10ec21e84ed0b5a14aa011c3eb00460044399816b1e75067e0cf8029853e13dc11380291086138c2d6419f833e0c241788011044e008c27b801f01c63cec0b583eb185215e4309843f005217fc2fc85f10032180c14486a50816304c2b9855b034910fe14f84eb0876140c08c811f0995067e14f822707d613dc275843b00460064008843d087e413c29485031042067c2d684e10ef23cec0b5856d073241342a745ad8b7e15b2294c3eb0a5213bc3094529844e0fac27b80230032004400f87791e7605ac1cc89e9084a102c4444227853e26d436f862d07d6073c01485a91176188c363907313963c5c3bc811f002217c4113812f053e26d442585ad09ee008c00c88210b7e3f742e6884d10a23b8c3d6852911c6413c31f46df89ea1b1a36ec4eb0eca1b2e21687510de91b1e31185a907d6007c6144645880a212231fc8f90c8a222c721832d1c61188e8c788c68c2713ac21d801f1a9630a22f1c40318c514068298f2889ef231c18484eb09ee102443c83bd232913de89b874b0742025c18485f90be20064008827704ea089c87d8f268997352c78b443982060b52215c3eb214902663468be680730a7c31140298b0a15fc14f80290e9610ac31186dc80530f041e485ff0be2140401c80290d4500e628086df09621b2c00083c1079215fc21d8019002210f421c84cb022a18fc01c846f013100e6258800109d610e401c8d871a8a341c6bf86c7052624c427b892880730004275843b0bc600e46cf8d0b0d8e18d44c045e38c2600046d98d0f1a9a1b2457f82930bc500e6309800109d6006431c803919fe355401d86c7212900e630986d113024254000802f00722fa48628c788c7f0004275843b087235446cd8dbd1a26360c6d786cd0c7e00ec30d84712129140636f86cb0afe10f421c81190a021bb426586ef1ef91bb62ff85f10dda1a8a377c57f1e2e131c67345018dbe138c3658119087a10e436f857f0d12132c7be83c10032140480f841e8a0310e421d85008dbf0a7c36f830b053e1b7c27585ff0be21aa4215876f0de910ae1e083c90dde1bc421547798022007c08a80e28dbf17fc2f886a9000210ec21c86231292366c6898d831b8a1d2c3a787431b5e35ac6e0832d17b11b2e2c284eb1875026604c808104a6109214fc5d7053d1a461e98778853f17542e985690ace1a444cc843b08720a7c43288ba8a0302644cc44eb8d9626d42b389070b76266436589b5103a16940e788bb0d9626d4275843b0032004421c86df0a02027404c481d8d9626d440e84f909d5207648189070d9626d42af8d89087223fc4d288e3135620744cc49038d96240a483c6cb0ad226d2481c567136923e64818f6112c123ce3b7844a91df0e2c78841638ed6058a371c76522691b2e47786cb132613ac370884b13ee1b8c35683e70f560fcc21547b587ce1ed2365c4eb0dc61b8436588f322b2263a365c6cb11e7104c477c9f713261ab4425890e8d97238c4fb86cb0e2e25ba365c99310961b2c47788f312c91b2e4c9884b13ee13ac37186e10d5a008c00888f90d9605944c788f393ee13ac37186e10d5a424c1f590070b9e213476f88f311eb0ffc3d548f3a352241a365c84b121a23d436587ab07d20ffc80388f2921b16a4839898e91f3264c42589f709d61b8c36f86e10d5a008c008816b145623e44c29093121928ae21d8439027638ac7168e2f08e213b44cc47178e2e1afa4fbc97b09d61b8c3708fae9273212c4d288ff127216c478a8b0c932713ac4c9900112f5264e27586e109ee16344cc49818c1e00ec84a460981fe18224bdc76b131d207609c881c92ef0fe46c04949937624e434689a4911719140db477980020aaa365c77911fd1b0e09780af03b113ae26c89490d8613ac27285d5087610e44cc86cb11760a7c00c80110ad20272365c43b08721b2c68b826910cb10ec21c88648133026489646c38bf217fc36181f9136a1ab4311888a929317e42ff86c30d5a07e427989b50c5a222e44585ce8f6f0f943db490d9f362432487c163131d222e4268edf1115223e00083d307820bac155488ba352245243ec3eb084921162cd884490f7166c1ef86aa90ef3c547dc458d88721634747482f905e214a439cf5d083521ae8bc884e90cb2f5c5f1484b8b3226923ebc13b0fad21162e4883d0d7d210e0e785ab117520d62078189215d20a6119839104dd20762218e1a901f0c3c8a747d981a630523e8c5ab01a607a23dac3812145)) (q (ReplayFast.packedGroup 6 0x26c485c859b0b6225f418a85e312b20b4c35688f4945704dc46f49fd81fe0b42468c20904160fa437591fb07ad2326468814111910a9e1f4800f0412081400e8305054e1baa47bc13711ed269e10380170042082c0d08dcd0349265e46189a70abe00842b4800f02ca230c27d8996934f15a400780210abe05ac3d18997934225ac2b488df0be6003c22c89a70276386c2b38443132d27ee30085f308420fc435086ea93ef081c105903093bb0e9c4ddc09722fd26d63b489b693571c7c7d849a5840e003c00b8205203a30021aec71f06b923b609c813b11d9266633c8c0093270a4447342e78f020b9a4b1c3e32065235e4b1837506e6235a4b1c8d106ee258a4c8c00f0042082c1028341067e1c540b3498f81be3812473c91f119604dc47349859302395c1488e6c93030a5c14a8e5292f7237c4b5837913150d7618a835c8127024c10c826c92df08cc7a349659f5a27d24b0c013001203824aec72b21d513fe27f81ec86870c641c2834292a30fdc16f911092931044810494582ea459249cc10120cd24c620880ff03e524a63ba8e7488f7110c23d492788120bc476c45bd87d616946ed85bd083d24562e1890f9dce358432f490d8b5e3d6a00fc3a3003d241e2cd88ea9207349c0068f688b7b16f445d899092031dac21f48ff8ed623e202fc27d05a23c1402f82a881e303c435947a187be1e8400c48f987f61faa471c1751b4122de0168057116e410214ec29d054a0f5a467c353069e3aca463ce4f06a239223bcc32b0ef102fe14a80be91770294022801091173b9c318c3b903cd17de1f391a48beb17d41c383190bee17ac3184851a0723e2c89148438a0a16bc29b47bd8b661ef42e44115822a3ed2008c0111dd111260088448903b0044621475780223d9a39cc01123a90a0600882808e53004461b470f802230f237ac0111895065e00881968ddb00446cc42b380220aca374c0111e551b0600886c08dc3004461546b580221ad236fc011195d1b660088c5e8d6f004461f46998022338232fc0111289024600880908c6f004434c463180222fe2303c0110d6d163e00887288aff00448f6414f8022053a2a1c01122ed0f4e0088f9e879f004430340258022009219ec63b00ae1844016833d20820f3c04283752166444a1e7c6111ff10cf631d86111f050b5e17d82d48157049c0dd85451b7601dc7df840f132a02ac0fbc3871e8d02ae29381bb2141012e2938f44804f1bb40138cf70e8600041e783c106820f2439c8367199233146698cf310860d445b640278156214432f86ed000209dc055804b05ae33dc37688510a86197c1ea83c900d615fc0de8097067a0f4c0fb80268aff01ac055804b10a2197c19e86dd07a71bd4667433d85ae33dc3ab86e11b0902ae12786ed07a6012c67b88510a861d0c40e857f01560cf22bfc001079e0f0419f81c7193a29345f281ad18e90cf6000833d1ace342c6d18da719122224593433d8e1e00047e6886110be3cc47b6833d17d22fcc7b28bde87a733dc376800107820f3c12783d30e860d021e9ccf70dda214416b83d30e86150c0008cdf198a33644218bd887a7150c1e483cf009a149c22b85eb07a63d1400a81271e4e1ce41b443d3800206ac66f8cc50db22f92025ccf70dda21442a183d3049e012a1e9ccf70bae0f0437683c9084a00043768cf70e86222c67b87750d8a21443a1870f0e721b8437486370cc621847988001199e33147c68ce685af33dc37685430b1e161416b82cb124d0b5e0088cf70dda214411a87550eae081c11b86070e7222ec31b83d307920b5c32f800104ee1d0c38783c1079215fc2eb8117203e2074212841f0eea1b1437486630c62367443080431e623f1c36f8211198922ee3768cf707820f2435e8c668cb7010c2294543879e259c2a183c90cb60c6c1b48f1f07a60f242ab8f2505e20bd43ba46378c6e18d46e5488b908633122d3c127037200fc2d348899e6e3d9243cc3731f6d210e4218cd290cb2dec588868d17052146671874b19ed212e1bb8f5890870cb4676481d800220746818d19065e31e240ecf79065a0cc464046a38c3a1a8a36fc0010dbe33fc61382971aa11a8e37286a28ef306bc5248a3302fa293a387c0010c22183468c46f5800233146758ce3213a3072377c63908c11b7e00086ef0dbe344a377c293052230d2376c74f19ed1b7e14a8c208dbb04746a146cb82523bf41dc841e83b304e40ec46c780220abc15580a51e590756008840d04fa0c6477c8c5703aa0f44387802513fa3f22354c467209519ee1e583bd067d026e148809a8c7f0044066902a8c5b38dc6f181ad1c31017e0088629186500d6008805f0069188e0068fd68c2704bc76745f985ba0dc47e244798d9a11e221dc27d0875163618c8c8a8023004446344eb8b3623ac7ae80188973423c42744ad84fa0bb416b443f87b60de420d443d870e322a21dc41122650a7e89386ab05761eaa113cd9516ad00e62e08608802313cc4da80390022089c2c684f50ee9089e008897a807313bc4cc401987be12b2008c011118e0c0c14f89b509d6184c2fc80390b62089c00c84f708750a260758288887710fc31142278072089c14f89b50c2616c42e6884d1dbe17e4463801109d610ec5ab914d120110ee01c8227053e26d42d885cd109a3b7c2fc843d16ae10ea21ec227053e) (q (ReplayFast.packedGroup 6 0x149c20f4083805a1e34041449b8c223ef21b1d0391c1d00ce323811d022e3824707829100662ca41be90bd0faa12c47468f310936210474f42cf86c6389416785a78e8e3aa21b1c64700ca169c3ea882320820d8c7c8460b9d2e09ac3058e44918f38942d38860917f3a047398ead085a10545d248b385de3c12318c1f503e615e4318488f88aa115c25f84bb0a36164a439c5930a82174c2b64353801a00240d2417f824a0d4c0d7817e90ab074c2a183d090271dac53147858d7e20f442a475785da09f43ef474d87be3d7a35ac3870d6904c616f8130853b000414e401f8812007a0ecc59f03b11cce1f387328dd30dd472e4553881a154a073c30701cd16b63b385ac8db70c2c526469187821a421d7cd610f090b0e1d782c28d6b1034374413187ee04c234cd16f17e919f61f7875685031ad4140431d879a0c722a9c2f321ed151e1c3869889ef00cc88d444b880e3fd220bc39f21a90e56185915286b3055c61743378aa6009c2c842a790e6172a073c0d5194900761dc8846802f204c00b88c305ba0fa452680ce802f005c4098209040a0b7415386eb055a3b541f8898b015e0b7447d80e712b20fdc46180d5003a0dc44dd897a854f005c409898b054e0ee41f9833705ba082410282a9015e1a7c4618209040a0b740cf89a111f622cc3a642a785ba082410283370d3e230c0cf89a111f616844ac820905ba08140cf88fb07be081c1fb82a707da25ac81988df012e1b9c138433792b20b8c4db42a785ba1a240018f07040e332467b82b90db60d6200bc01713160ad440986010be6081c104820505ba13dc39b83e90cfa223c01382a908de0e5415383370d410a9e39b888f040e13dc15386db08950e561f48395019d0cde25884c909be081c1028547082e33ec19b8d248a8f342c19b8d7a802f204c45f801711850e5636d8cf6802f082410282dd033e23ec16e82050412067c1ef80170a8e24b44088809072a166c2d985ca8a8f233c488401785ba0dc41028209033e233c2098207002e008410588c9118e27dc7e18547034123261b883ed132122fe16e88b593ba230a00ec00f002e008400e81a90e9a166c4ce48b386e226620cfc3f1033d204e16e8289102522c634d82bb235122b6073898a915326d44c540cf8c0217cc10482050552033c37548a5873a265a409c0df1249185e01986171ed51d7e0308feb1d4e3f9c74e474d8b4206a239dc8d105111ce6171881323551cde20482eb11a11cb61ef8c4682b70fec3b5815a8c33146c29f44fb87be16840ed43f58d5e32321cac9b101cf155c07343598412082c6748ceb07ad0d1e1a38749067d0ac64d085a107be18042f98209040a077446180af05620aa418386a081df0e0c4b740e7801e005c4cb80e706e215a44c883ed135a237c49a85b506ee25f4077871906b21da44db8679208a3004186856701390d661fd80df0ebe0b7477b40e78ad2265c2fd860506b21cb41c3899713220fb449a88fb132e26441f6800f003a0e544c7899107da003c00e84fb01ce38121cac0bb118613ec4d04359932e008400b80ef034a25f44d688df0e3e3592077c207070e269c1b540df8512037c1d389bb180219e445680ef0e6e39d2077c28901be0e9c4dd8c010cf222b48bf820701de06e41b58359116503be06f83a71376300433c917f10c60a2445681ab037a22d206fc207001e005c0108205003a0fd407789a501be0e740b283950e8a1cec3a6873904e2027423788a51c46387c70a8e251bfa186463d90da914b2294458813711510e56010800f02ca081472d8e751c4e264c70540ef87ea003c0108205003a0e540b288631cb639d471388e705220a4c70580ef1d49218e3a7874b18011ce639c8e708e8b1d043a28c008e730fd4010800f02ca385c45f8511040a394c2eec3310bba161a398c7b30d7d0e561fa8207073a264460083b90cf20e547328e750e6e3d1c4be837711bd0e564c883b90512081c104918307291a8e4c288d31c0d0fd6144800f002e081400e83f5073a0fbc60089a50e721cd433c87410e62301473a839513ee3a0c72d8ea50526232a1fac8c30512265c464897b126a237c4b589b10d460e444be83f5062a3edc4058ee310c62444467895905be09ec66588008d4708147328e55052618046008e830d4639f2469c98111d90fd61fa83f711a6233c49d48ed9c020a4c70148db8b663d8246bc3df1b4a3642469c3f907ea2412467c207041210444fe48c987b60f7448f47618b621d821aac27b0d5e0d5245fc8bf1192236a45fc8ed11ee25a245aceb9040e08147288eb51d5e38a4030834f065600dc7b18f431d7a1cc475d48ad916a22b417288be918f235c46348cb924a232c1bb8922918f257c4b8837911a50e561ca8919127e0b944a94395872a2494171892e872b0b7c17089868513082c1028a3307720a241cc83411f9e0e521acca4f06b2231c726435986b2233c7584a4f9d6e233c7274a4d87462662525c76f22690a26519840b122228cc2048959149628cc203897d040e28cc2dc889907e61efc0f782890eca456467c88de85130fcc3b086ad0511292e0e68a33080e0fcc4b5893520fe25f23dcc7b903bd0e561ca8c009493292449a4a33874624d45198424949326dc34689a094670f641f383eb085a25ac600867911f626dc0e58765040e082410587710e6e) (ReplayFast.packedGroup 6 0x1f3c3ca8bdc812b01bc72c80331d3e01e43088e25012a3aa44428586812b18ac29284c308b101fe01582651ce501e60378e59005639cc01b82651be100de23780331d3e08a402b84751d2e00dc02484d51c1201fc3e38eeb00f208ba03fce250b0e084c75485811d4500de0158e7319e233cc4c18ea3006e0a2c14b8e0910ae130c08f85eb220a3e1425e85210a8211b201bc0331d3e389401b822910821f1c775822f09aa01e626b84ec80df00ac12c8e7280a718ec028c24d1cc1013e81f8338805700ac0298e59009e014470780331d3e389424c8f771d52045c12f82491ed23a047308b1d1c8901967cb8e60805737c40198e9f1c4a00ac0328ea300de206c74b406f80a20c6a032c0531cb2013c490405380a2383c0198e9f1c4a00dc029806f1d4601944308f3121fe2104704828b0092132408a40659be23a7c26b8e9700ca1b34167406f9be23a7c01b86d108823cc443085dd00cb11d437740539d3e014c7988861103e3a8c3688065012a3a5a032cea31d3e137c0374053a1fe21042208e0905163a8c2648fe080a3019402884951be10146032846f00a239640198e9f1c4a00dc02990ed223201fc3c787951c123a8c79888670c4e1324420828b010e3a9c31a86cd08c101960288e59000a39840198e9f1c4a00dc03282b505763a9c03c8ea30da211047988861013601fc6f8409b9c4a00dc0198e9f19e233cc1298d151d020d2c04a8e9719ae26542418e451d5206bc7a140958c2218e4331407f80663a7c0288e591c4a00dc22087cf0f2a1b440028e610f22355c72289951d2d01e60288e59000a39840198e9f1c4a00dc03282bb1d4e195415a861105ba189c7a58e09014243fc14886170f9e12c43ca84550012010c7938df104ee1e441b08e4480cb01946f8805300f23a8c7a58e090136446436684751d4e01f626a8e9680cb010c0328e091e963a8c03cc6d108820a4c04a406f8bb63a9a032c6110142026c14886170da212c48288ea280a338943178051006200ac7048df1092a215a028c0511be209240288df10c5e00cc74f8e6120721f543cc8495103e3cd442b8ea30962382405080be80a318bc02780331d3e38946788cf300a206cc74082471cc240e43ed87950fa611bc23a888f09a63a5a028c05100ca11f474b406580a211bc891878d1eda014c81e405190a239846788cf321d23cd40288e971036130475140518b22259a019ce2519e233cc0288e0f00ca39cc0378e97091e37c401580331cc2001472c814500ee391446c82611d0100ce6798cf1091e37c401580790c4a05140248e591c120a4412a8e8100662cb43e4912280df019473980511c1e389486e84931c1200c40378e6100fa3cd408c8e5880fb01bc73090dd1c12028425884c11d4602fc3ce87cf0496084c72c406fa1ba38242498647000a39644a58f351d4612c414a837c80cb389402890dd0ea23824740803104d237c4019825d04a239641958e611c1e014c86e8e0900fe1e3c3c68f311dd6083c10a821305161764751822f177a13b2028ce2500ca019c0388df11cc201bc72c844f00a2125c7fb8ea908c609aa032ce2519e233cc03e8e59049639840a28e9700ca125c87485251d520974739826304c237c4740846380560cbc019807f0f261ff43a591091d59113e12e8e72828b013c2408f8721b21644874407d9c4a01f473082511ce6437426b8e091d2e0466148803704ae37c402c82551d0200cc40b40839e9a3a5a03ec0051ce601f474b84811f0e137c2988ea70c82099c74087a90a8a391203ec0051ce609a46f8805703fa18846788cf30866191c378811921ba124c70484dd1d4e1d44740807d1d46185414b82130cfe22dc3e3885b06960d3c7b686f71c8a136c2688463111e14c41a9808308a214fc7a04083889e1584281407d8926130486f8f5280df001473982691be200b4310800900de391424b90031fee115c7128ea90a2206b40928144806706cc8018e24800b01f46f88cf300663a5c67880831d1a123c74f863b0c22135475386cd0c16001470740838106383c305c0330bbb135c74b4083807601f46f880831c1200f402e80331d2e135408e8ea70c823fac3ea8f31088204cc751828b098e038c04f885c810701740198e97224a1f1c7758feb010101f60418e8d00663a5c03e831b89ae383a15bc8910101020e02b80331d2e0adc74f80831fd640e475384df1c1d020e01687d51dd63cc404190ff088211bc7048f4b1d450ade0198e97090218843268057056e383c26f8ea71fd61f6c4df831b0f2a389424dc7911c890ade0198e9709021934016831b1c8a2364135c7511d0101f615b826b00fa3a7a135c05708ee193c775808280fb01f416e820d04521ac2040c4d51d4d00ce106808100661d4416e822904d900ce040864700ca00cc746803b04d63a0424d87d50b4f3cc4250d0d30b4d126e7f58b291d4e13747074033806611bc04080430c42115c2888f7720063aa42ee8e24859f1374753403381020b74106849b1be200cc25082cf1d1a207c86e8ea3055a234c4f542cf8102126c6f8845b059e182a24dc02d2011020674f849b1d3e191c16e820d045211bc23a84711be23a3401988230086020487f80670f8e383c7758b2890473a7c16e820d0452382424d846f08ea11c46f88e8d006600f4261808112c23e1488285a907e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x484730901f013a38940068f650f8e3bac8618e450a8a135c7ee405180663a7c0158e8d000a11c474b84d51d4e183c366805080a700cc74f802b1d1a001423b8df108e23a5c26a8ea700da11bc30781c504ca1b747398e090d9a097c72c8051a18e0a443e587ed12560c6a017c6570ae500160198e9f000a121474b863900563a340288df1005e3e02028c49f000b014c4338795000a3a5c01580511d1900160158e8d000a37c401991fd1d3d014e0158e8d00663a7c3078fcd0cce012c74b4051800a014a025c0331d3e18d4040400580663a7c0258e970c720014730802b1d1a09241298e591d0201447ca90b5118d0146722806300663a7c0158b771d19012e0258e73000a39841248e5900a238241298e8100d600cc74f802b1d1a135408e8ea7203e40dc4448e2480a300cc74f909d0101012e02a8005800a396412d8e7300963a5c02890591c1d01460198e9f00563a3430780051cb2096c739804b1d2e3444167404b800a396412d8e7300a2012c707405180563a340198e9f0c1e017415b404b800a396412d8e7300663a7c31d802b1d1a183c26f8ea7112240dc15c806110be3914775822d06963d3a002c0051ce6048450d4037837a240a019c04b1be200cc01b8e608097012c740805104c23962028c0331cc2012c740800504ce39ca025c0331cc2015c0158e8d005e012c02887db0f2a209c04281b11c8a3d34037404b809639640158e8d005e00cc73084731d2e3d3426b825d1c8a39cc46c8e0e80a3012c72c80331cc200ac746802f00b2383c0288e4511b2113a028c051010501660288e97009639640198e6109be3a9c339844e80a300cc730805700563a340178f7f00660192025c0331cc2015c0158e8d005e186c02580510f1e1e3440c8f311eda04cc10a90d3064e0ca402c84d700df3e5c74b40599d52187c145802b1d1a2bfc258864b1eda3bac0198e610c3607fc2188cef1c1e01640438ea3051e1a2c26a8e970c8e2bf47c8885b057e141440386fa80b3398475384ed219901460158e8d009600bc22f8e451e9a3a5c0198e61216e1282025c0331cc2015c0158e8d005e11cc74b8f4d09ae39143a3834f1d52434c3e38eeb04561354276403380563a3412b824b04aa37c472c8e81005e00cc2398e971e9a135c7228e0f0362448c2d3878e80670144712802b1d1a092c72c861b04ae37c401782551d020944739820700963a5c02c84f71c1200cc3c788191e622bfc220813309623a8c1459023156a3a9a019c02b1d1a00bc876845f0065012e0158e8d04ae37c401782551d020944739824b1cb201bc3c788191e622bfc220813321a612c4751828b1d521d048118ead1d4e1b3c243804b117d01be0158e8d04ae014e6f8802f21da0c6a028c02b1d1a095c6f8802f04aa3a041258e5903660af43e787952246383c2ee804f88e60ce2025c02b1d1a1bc43738e730cb23a8a01bc26904c639cc0028e58805b0924730402b805600b48018e9e805b124401640339c8a22ec707402d805601342968ea90c1a00cc01b8df10096396401690d31e62218402791711d46176c75380511f9a01f2028c47500f9013e293802a80970b340154037806e00ac2968ea9006618340268527049e1df487491711ce612c472c8ea30da20a4c19682110f963cc443688610d2617843314037805614b475480330c1a398429390e91cb200dc8b0833d1c8a37c40dc804a806f00ac29390e91cb23984019852d1d5200dc6f88475005a3a5c86980ab0f8e39147759012806f39840158527006607040258e4520261f5479880368097013422b85f3024e01a40258024806f00ac29390e91cb201348b88ea30efa084c2618e08806700ac01982cd1cb100ce740802b0a5a3aa4306804d006e00cc730824d04a639cc6f8802d0a4e1df48b884b11d46110436882930f963cc443688610d261784332404b809a1df435380e880673a040028e7304ca37c402b863b006e00ac0268cf119e6070c293877d22e23a8c01984c3097612fc09481271c1221cc72282130fde3a5c24e87c6806f00ac6788cf3006e39840028e7304ca37c423a8e970386149c019877d025212ec25f8872806f00ac6788cf304a637c423a8e970a4e335c4b3853d0dfa1df2019c04d0a4e012c3be8167066a130c25f81e6805700dc74b804f00a6391403780511d0200ac73980331d3e389403c8ea922022c7402a8df080f3013c01b8e9700a23a040198e9f1c4a3ddc2928df121d211d419c88b91cb1013e01b8e9700a23a040198e9f1c4a11bc24c8df100b2013a029c05300df00cc74f86110c1a39643978ea880a7014474080331d3e389401b8e97005639cc8808df10086014a01bccf119e611fc01b8e5921d23cd428d84d30f3500de23f80511d0200ac73980331d3e389401b8df100863ddc75480531c8a2c7402ac24f1cc1014e0908f68806f014c0288e8100663a7c02a8e61006e0cf202ac0511d0238940198e9f1eca1f3c3ca89950935014e0288e81005639cc0198e9f1c4a18e431d86351d2e3984753847f048a26544b3824f0596396472285311be23c7c7b28055035a04941a5807a80a300ac73980331d3e014c0158e7300a238940378e5900f201fc6f88057012a0124704874901363aa204ac06f1cb201e403f8df1012a382405f8ea90c5614942488456817f015c712809b8b0e) (ReplayFast.packedGroup 6 0xeec1dc815f1365097607c825c84c3478c0ea825d81e600920afc5af025e10c421b8433135226342cb85170ed620c40af88370e321c7c29b897f02e20e4c1b440818816020212ac4370866097210ac41100fa07ca107c431086e10d42cb825480e301c447041c383aa103c2d481f31dce06442c1810903860a520eac0f923b906de21b8435039a20920afc5af086e10cc29a81d50f120ecc8db4071836e05d403888e502ee23c42078cb280e710dc21a85cb00e621341d6880480e30a2c0db826702ea05dc038821502e2083c485815f12f1083e3b58175122616bc10781050b3205c414881f313460984462429182ee103c4bf421582e224244b9815f881e42c2082c3db06f201ce21b8435054e0ecc412407187d605d40b88071083e16a4148890a80e305c40ba807107d6057c022890b03ce102c010407182e205d40bb807120e2244a038c17100e20414867890a80e305c400a807300e208540b5836512f1085621884330a4e3a120dbc267036e0a5c47e876513520a044e5821512d90a5e0db822d85161dac4c641b784ce0a2c47e81b7045a26a4489814f131908b613389a9051616bc21984370a6e23f441f878b07f610fc107c9cb12d906de21984370b5e14dc41f87af0f8a0734107822d0b2a23f40f6840107e62634839812f036e0dc443e895b05ee231214ac05d0fd108562da83ff0e3e05dc10a8375062a45b2130c0f904c1053e1f5840b029d04861f5840b02410a2e12989b284cf094c4d982670a2214c414542678b2e16d428885310bce10c421b85e50bbe10cc21a8267045a20c428b8515027606bc0d688250ece1c244408861052a0a5c237866108fe126424b8df8852f094c2b6429584a615b42f285df08de19842188433052a3afc3a88ec2852b12342458df68517094c218843319b60a2c66a42938ede1cca148c40b004241ca147c76b08350a2e23f856c85130c3c78e428191fa46644bf426b82e2251a133c437086a16d440241d5886e10cc0ea42658b6a08b621b843304590986079805d0f4509760be8c11085e14da0eac1d5220d09662298451001239aa12ac82d0a2d083e2db820e84a713cc462424d8b3e04e42898d90848b04bc09d8bef12d908be18c899e845b075441c853684571e2c4bb4215886e10cc38f853a8427073421b84350aee1f140f642118f663642107c7dd0f821e2421b843302ea14da105c2330722103487582c705b5082618c838319423424012420787f609ec1ee82e6840b09f41dd831f055622cc023802483ff3b8c76f88b083fb0b8c3b6887a83ab10d421b87f0838b10348de41c38212423405641b985d21f7a0cbc3dd193d059e20382f1123a46fc11983cb0e321d6c16940118b8612a42d5807f02ce0f241e085730022107a0b3c1cf0d96164a0b2c3f103cd006e38f88fe801f003c00d414f801e24520a2c00f10a9050e00788ba8267003c2fa4121801e243a08cc00f0b79045e00781d4822b003c3634109801e18fa008c00f00210416007844881d3003c40e40df801e19f2067c00f050102fe00787288157003c38740a1801e1bd204fc00f032d026e00786ec812b003c1594087801e1ad2042c00f0d81020e00786e08103003c36f407f801e1b6203ec00f0d6d01ee007854680f3003c32f406f801e18da035c00f0c0d0196007858e80c7003c60f4061801e15fa02ec00f029d014600785428077003c1e74025801e0092010c5790ae5005e1ed815a801f0144104800f040a230c0cf805d002e1714028803b0041017600789b100a2081c1058205132e22941f783410e8e09ba010c0df1315005e02882890db627ea007c0510c0217ec2f982070c0a0814007828907d20a2c3758021002e333c73a873b0e6e102c211826f0dca033c7d286a51a9e2562010c0511ff5003e47d8065131601840318051001e008402e806f02ca25ac03580511456385a037c3df00a20824102806f083a20343d9807907da3b5434f82b080f3014406f406f80a201ae00b828b01bd0176032898b00a201ac0378e7500ba26da037c05104161d146d480de80d701944c5806300a2003c010816512d6218c0288e751c4e017409b88dc80cb22b401d406380a222d2030c06100a20a24031406180c2018e1fd898a80c301441f9902680bb0b9400b405987de1cd202bcf611dca3b3202ac27b05890146461830d00a2230c18488a880a3014427488c280a7034c2d585c30202222a028c05300a2230c30085f30d423a9417f8a4880a7014c3a5874f2089014e09088c280a30c34461403b807626c2025c1711c1900f629f859280771dac4c540338436367200dc109020a00940cb801a805b19e417a8275008209ba015c05b014219aa002c0331d3e00ac746800508ee37c42388e9709aa3a9c025860f0076396412d8e730d9a21a40198e9f00563a3400284771be211c474b803b1cb2096c73984d5007a1514722875f005900f60198e9f00563a3400284711d2e11bc4b38e6109ae0d8a01dc0531d020014237802b1d1a00cc74f84711d2e012c23b8df1086233c467981fd007601540de81c11c8a38940928f6506561f1c3e68eeb0f4a430c0a18e6103ae259c12784d7099a39cc707854100a2016c7048777007a0474262809f01c101560298e81000a11bc0158e8d00663a7c2388e97009611dc6f8806d0dba38240288e73049e)) (q (ReplayFast.packedGroup 6 0x32c0c281c12361112604e8169032611a470e8e1b1c3e11c450d42a98552131c15543d786ca031c17e83d68883156c2e2850287af1d2c13a43a1880a1ef2102c3a104e900d611f8205006a0f5a190c689115508161908241040910de30e8fc0886b19ec78044338d5a1eaa218c1b11ba910be2f59096884744bc156441f842e310478043d38b3229c21e7c2af0c520aa21dbc3b71f5e031a1dbc2fd018d067611f819d20350eb62cc8b5c86cb0e8c063431f8be22be2063c327018d0c062cd8876847b1dac3b38bba83930724750421197122e1c2218b84818f286406385550aba22bc475884f1386288410889d8845f1144315869883f733dc67a859083d3166c55941c988e23a620ccc6752151032e1b280cb0049064e0e48a2082af085c1808ed4819f0fec4268859122e1e2c14740c78aaa28641fd85b1018e28847ad88590f1615741d940c78ab610842aa8333039e031c067919f0aba23ac4268edf02ae01ec5108a1d13c6286c501844303fe46ac7478e670de6289a0abc9c313c6035e76e8a0e819f031c2ad84210aaa0ccc8cf8a1513be28445098443080a1ef445e817101d61714747834f0ee9031e06b8421233e156c2aa855d11d621643c5810b1386283c1bb83a905ba287450d8a2108860fec3d586ad11fe1c64038850b06660fc42e28503019e19b410b839d047a1aec76080c7203e066206bc0d702170e1c11740d78842156c2aa8333233e28241d688f50e321ab406b854502ae064c0ae81e881af01c42e0850b0aaa0fc40fd831f019e0d3c233810700fe042c2a780a101ae35c21d9c9c3087e281a0b2c0c702c90eb63f588ff07fe28221b7c31906dd0d961b2802487173d6c50f437d87f62402199c3f112361a62159c001066506663ba8c51079634cc33d41938332064c159436587a641aa0f4c5c107e213846a584af03d2035c03043638afa02b211ec46b047a19721b0c39b05d2085c04691c685b70f6c43c40c7818e0b6a1abc6bd20d10d3e28580cf0e4e1ae435440cf80de033c338852e869301b4244433d87b60de41534339813a3da403381f4866b165c2cc8aec865b1d9c57c432b8ece289a194c76714f10ace03083d30565055e0388156864f1dac50c431b8b620c6a18fc9f9142e28542d88767063716b47aa8f5a82d73d542d64015802a00240b542e78b32110c2e4882f096d08ee11d80ce85b7035c01242d383f22d4a167c349000d0ac6380812b0a1d08561c390be80fb01d4158402f882209f41f882c7005e085403e80950e463b9a017c181028e00ba039c0731e310b361f181dc859717c45b142c787e2439a162c2eb0d0d0afe15f82c482a7054c06b8f3a82631a34098402b8eaa3d2200ec01d0055001e00e8006858b00742f442bf803a1e0a15cc01d0ef50ade13f809e83070fa40c142b3895e1c12158cc571df20692041cd6d01050a762cd8ac2852f0ddc60d40739dbe250438c8ee31eea05c41b5823f19160c7c039405f9e0a0aa402f832105390a463b38bd285173f14426420580de0812010cd5b1dea468c0aa857b018e025401083c3025a026a140c407071221f2133ccfd1ec109861fd82e31da62d5a12ac2e307ee3d7a129c405039a3b8c76f8357100108b618c83831921087613e840d1df234346118691048201ba109c38d1f89083e426894c836f1c64011418d90d625320c1c30502871dbc80341218212435a08dc217230d03a610b821c803b0a2c2d880e9003a166c21b843503962092082c7150f2d03a6145811b135208b43b287671372041407487bb003a072c21a84370516166c2d8880311c21afc4b683e707321c542a6895b080645f449b83e504f6076c5f883b682370074145859b039610dc21a85b1100a20c408d88e10272095208dc28b0ece26e411681058cd22312074c01d0516166c0e58437086a16c42bb40d98506027a064c38d1fbd02a620585c103061a3a039c0c901b20092024c5c10a0e16a40e781f51dce222c03083c9015100460838010803b00744d788fd00e60fac14585b10092244c0e680e9134616ac20f812f041e15544d440e9880a094c470828b0b62166408d82130eca05cc1404049886210cc2e0840b009204843478573025e26a40a1820f1e3233540c68cda80e7094c14585b111fa2634470876b01d2268c2cc81b7020a01cc489896d06e20ddc117897e81d31dac2d880e9135209160e7833681d316ac12280e884ab10c421b85970a2d094e00e855d135d03a621884370b2e194c7ad40498b8210c4219868f08163cec052857301d201242a28e84831b11fc3be4183828615ca0abcd5b00fd046e21b8435039a16cc41240718a1a064c0a6877e803b23f44628071003a055c0f291c507760ee406680c10236094c4d989130b5e09544bf83930297052c0afc097038d052e0c1818d0211046e0a5825d012a07ca00ec07102be046c129801d226226ca00ec253086210dc219801d025e054c0a38913136626a4130851712fe20c441b871f0a69099612e8630803b244c00e80cd0182099200ec01d03c1099604a8938823701c40af81cd0b6e0a2c148826713520a5c1328f3b02e205f44bf842b0716046c0e3426782be0a2c1488266852f04bc10742918b2e16644cd42678516099c42688eb1319099e2db81cd086e10d4402415f80e2094c2d588c51146463c06981e70f46) (ReplayFast.packedGroup 6 0x3b8c8298f61079609f41c084a0896f16cc10742eb909e45e417544af909a3b8c7b08ba288731ab421c44a9831a2b3a250c18d1635127e2d984278b3214021c0c38d19150d9617b84092396050a175c84d109e3b8c3d98f611692109c584428987020baa00bc3650512005c225c76716cd005e00b900105110d961b2844a89370c2c8038b98892b0fac8cb429b961a02ec14d444b89362874144844b09360caa225c49b092a0a243b280170616112c84989c30b6217244268ee3093b278c67c8a0e8937005c3718288892b005c24a8821011a16c42e4884f0f66276458689f4892b125424bc4f51385125600b828908061d94249855504ca125c24a89e2892f0e348c842658b620c3c24b8a87159e099457944978b62125c2e487bd109e05cc3d9849995562c3458d4497880e1cac1c6814307760da40b887bc892b100c3de8173141d124e29884f506b91226201907e851312241448a1c891f3d6c41e802889130a242448b5c891b0fa4245c303209d122627a8289179216b444f84839012173a135c38d200e1cac135428989060a24501448389060a242cc84858be2289a1cac40b0729120e00b82890906102c242848787d60e52242c08d090327d42e7884f0f661202241c289002e173c4268ee30ede16c44e189e31ec2283c185842689032c344ec446588ca012a144c481002e0a244108ad28903166414484830b3216cc2e6884d002e101c1c68c8b07760c248274427880e0e3480383bb19150a2614484f5002e2084240428989ea0a242e7884d1dc616642f88ba319f229e2144c0170e56479414484270903166418f4427802e0c2400b84070e560e342cc91cd02e20da41dd904e85130e3420385990ede0c3c3da8289084e0eec1b48171239a1202241ca471dba2d32240ca3508ff2b6c38b8a8688fb1a34567447b8d1a2c6a237cedd1745012e76f8ee30b7e14ac7ba89410b12012a235cacd161a2a121b1c363139111a61ee8b2e88cf36440ed81af22ca15545764463835e12e2227c41b078f204440488ea851f0fec14742618ed2098219dc7690e710486006812085670cec159405585c20152167c3ff059d0eb63b584ea82df08f40b7435d811a288a0dcc27d037103be20680ee85d70bac4f44133881a04ca1a7c3f909fd0b3e0bb835c822f0fb408b417f8b360f7c14f416386ee2e620adc3df1575031e2cd83df054d02fe1bb83c6809316cc7b74017802e00c61eb8326802f0124298801702b60eb40188a4715a616cc1fc85cd10b21e2c21f8b4316ba15541d688f90e32058c35683f90b6617344268ee303da449c0b88f6110b21e2c429882b01d62d345b08319070e42bc1e280bf160e0f7449681b10ab6412c2338b58817f1c6435680eb018e0344695904b01ee11a405f4031875a00c456985b307f21734426884f10b23b8c3d9878b03da111454f4031806228c2059c59b0b322a5a018c3f90b66290c4668a290b3223e42e69127109a213c42c8ee30f661e2c0f68ecf1e420064092805b02fe00c405982ce82b72d5400bc365069e0fdc00b80490b6223e42f885cd0e32213442c8ee31dbe1e2c8fc843f08c607fc7b081ed10f60ea40b8837102b6113a233c45b08f5056e23384f502b5119e27a80c6889f2e8c0658b3b158e2e0c857821705fe113a231c5b10b9a21643c5843f15f22b6c2318acf0122031a231c5b10b9a21643c5884f159e2a1c223c3ed0f6600646c88ecf06e20ddc0978ae322e61c54579444587be3b3c0d7892c869f0d3c2aa8ba8869f118c199c4f514310afe2238445057d005e024846707a60fdc51a85b3224e1734075884d10b23b8c3c581ed23f205c44e18a410be207fc53c801710f613bc5288a2f0aaa0ccc1a7446794ba16642f88a6109ea2702219cf61171d01260248433064d11262aa846a886701241ebc4f5047901260248a0308ce0124046815ba33e44841eb89f48093119c080875d00920eb41fd8b4d148e0ddc2d885cd10b21e2c00c843300c22a7a024c4f50892119c08085c50eea11bc03081a70092384489881630576056a237d1bb22d217c41eb8b3a889313d4237844908ce0fdc080875d0be22e8c2d883770b9a21643c5890100322e0c0308ac688df11242f8846d89ea29e2233cb55143213d4233446b975a2acc5d98b250b620992233d14708c717c45dd44618b32165c535445f82721cb222ac2df147d09962cc8264876f09ec1db444f878a067a224d1bb223e44c2220cb07169a0f7434b4433887e2d0a1ebc2df02b50f1e1ef8fb684cb02ec369407180a23c02024c5a90b820124066888a80c317040388265019a030412e806103e909962e0807102ba0994030825d04dd0ede1f281cb062a1ee20aec3ef02ba07821b2c55522610d8e58689e484df3b9c1e283631115027614381dc808309bc13a804101390c8672a89551ced00d613e8034811b031c7d3808c8553000c19083d0811b02341db41c18b62278c5038a2113861f5c507408d818e1dbc04641858be2280a06dc5990be102361db8441084222bc046876501d6031c17e83e9074610941f9840b117a278a046c44109c6031c17e83e9209e0d940468f1f0882031c17e83e9084a10841f98765115e10cc6a340cb944e46ac4f1408d86ca1d940138441018e0bf41f4842508420f0c1e283c701b616441eb82a9042e098c8748449011a))) (q (q (ReplayFast.packedGroup 6 0x443c5c742f98b322edc16ac19d15d50a6e0ce859d14fd08965588a81033b10144a24195861e03220b1caf5109a3b8c0a2cf61173d012e2008944802f012c00b8a70807301ec1ea84be802f058c02582d5002e0fec01c808d08d2155489885b1054e0ddc5054017832a067c2e28775007202342f68017028a04cc16a8ea510ca0de41c88e82832b0b542aa804b002e051409983fb226200e4046829b0e561af4227837105ea071201cc04b05aa005c01c8381088a11a417c41338e5610340e783ef070e04cc18c850b042a0674791803b032a021c7258225004a0d0414182b28703005c01c8017028a0b54025838104fa034417683a905f20f6c7808b7a875309f406883f105da0abc25c868320d10e0625b8b9915e216cc7b08ee3109a15547ad8bc285f32e644258af085370f741ed8b0a828b051402589d105361dac02581450536005c13281f913c10a6e0cf81450096284a0a2c14502c71dac16a414580962aec16a8145002e03fc3ae804b02c6241a132c3df0b3616cc1fc85cb054e118c8b24145828a012c55d414585aa166c0cf8265002e012c14d85c50eea0fec2cd89630e5605142f68ea501de21920a2c59b05da05144754265802e012c0cf826523762eb455d80ff0eba0a6e475816390b21e2c0b1801884cb0e048dd804b05aa056c132829b11d50b56025819f17590a6e1fd884f10b21ecc3c5846700310996541884b154905160a283fb12c6213c42c84a90f16111c56b4145881a09f45568ae520a634343d8823f1692051403d8b6e848f0fe41ee8296833f012c538801703f2012c50e8017003e012c57880170096067c17b81c1048e46ec2d885cd109a3b8c7b08b98848f46ec2d8838d1f8a3ca20e0c7671791067e02584f5143901263d9804882f31a3417281788097005c0fc804a82cf0e240b3417987ba44441d8829a8097012c0e08a348097012c0e08329009607044098265009502e65208b0d145d012e0e089c303820be4232884d1dbe250438c91a90d5a3b8c34d80eb1eea21643c588531056101422485b3002e0ad40cf82470416012c3468d8111aa294c0bc855509de297c52d80b905cd012e76f91a9147228dc025855509de245c22d8a3d14760ea42218478848f2134771869b01d621643c58405147e298477083dd05ba033c4ae8a56833f070417c844908ca2134771869b01d6005c76f91a90d5a0bb416a8c7f04fa250438c85c50eea10fc068819f079e12e42fe855504963c0412390648893070417c84970b6616642e285cd0892213224bc465109a005c20482f720a609f42d9826b074621f2135c26b148111962d9894c887f298c52c8a2f07be033a17cc1c1092d09ae2cc85cd109e45e45174265802e0be47fd41c184d60994193826b04ca0cac00b840904d61d9413282f9096a3f2c2aa81c084d710fc2cc85b30b9a21342e2826504d61126232850284d709ac21fc26513c509ae2cc85b30b9609ac132808d002e213442c878b11e63b8c2028a1922420a3c20e837105ba3f1424e43d1881a3e4a135c26504d6278a175c9c50176276a135c5990b66172c00b8265011a09ac42688590f1616cc7718f61011a10141759169125a10741b882dd1f8a283a175c08d089109ae2d9884d1dc63d842cc82f90a9a1dbc175842d071a2aaa132c3d1095e09942cc88ea84cb12bc250826504d610fc00b44b987e203441768f05079e1a8221fc8590f160fec21f84c510b21e2c25c44c585da067c260c21715b50f3e1f8827d01a20f3a0cfc27d033d12e6571837722d63eda25bc2fb081a073c1f8827d01a23c141e7802b00de01ac64144af84ca1302219c0f501f60092132c5990b66172c25084f50b6609ac00b884d10b23b8c3c58f61174609941fc8977087e2c6c2d9884d1dc63d8406882ed04fa3c045b64265894209942d9884d1dc610ca02fc40d039e0fc413e80d105da017c25640b981720072250c017088b1cac3214035800200d220dc76b0ece2ba2135c26b07a309941eb426b84ca005c1e8826b0972213c3d98a87161a2b3a135c5990b6609ac25b85cb07f216cc426884f10b23b8c3d9878b1ec2174421f8171088a128420d84af12ee2a2a20dc72b083642fa25bc5b30b32172c559884f0f662c34592441b86e20e1c49683dd15110f4625c84b7098a0f4442c878b07f610fc54388590f16213c223801906ee2b521e8c4c5096e106c00b82ed04ca21643c5884f0b8a1dd41e88cf706fa12fc53e44c5896e13061328aea897f0e1c08b44b784ca005c2d985990b9612a425b441b802e09941358381083612e62d8894c88372164575878b07f612e420d83df150d12e61bb8ae287a31ecc2cc8b491e4202bc1e8807b15b509ae2d9859904d6172c25bc5b3109a213c42c8ee30f661e2c7b08b8f0ba2111455544a998fe2132250c3f9087e2a244bb8aa0893f09f42a9438184d6005a1b2c3dd14f509ae0818fd884cb005c00f801707020994196826b04f31d9c563426b85ee10242d98765096a1d9c5c186bf0f623b8c7b08f7504d62e8a132c265150e099400b83810396102417b8765096a2b6c1f186bf0f620d9457183ff062a200413c91c289270eec64a4265880a1664249855504c90e0600b82f707022a1c2d884a9129a348c427873115b50e0620484a1093e0f2c2d9894d109a3b8c1c08f61155512862d98409096e) (ReplayFast.packedGroup 6 0x5dc38f8efa80bb07540e180f300f20a5402e83bb019a042404f9166828b1fdc77d4143805a400419940df87da07442078387063245cc7c4834118d23194159806502c503660ba83a0814f16bc2e5409185ca1aaa045c04b15d501fe18c8383042e0cfc6808b3c80fb034417f8383042e3c0433d827f0142022c11c9174805b01fc03e85990122036447580df014e0ab42cc88eb10b21e2c47f8719005a47e40778a02805b1664475884d106e0fec3d586ad11fe1c640ce89db070e1c8429189ef02e20644421845b0632170c01640a78b3223ac42787b311fe1c7c0ce91c1014e279c58689cc814f166447588590f16213c3d988ff0e32103c05391f901de0d8a053c59911d621643c5884f0f6623fc38c83fb0826271c1c383df028a3b3c7a3841d13de04bc38a834501de092c1248a01014e1d4a06fc07d0b32036447588590f160fec3d586ad11fe1c7c0ce809100fe050c0b6818523f23b8416e8ae3088230b420880ff0c12479c2bc80de830b166447f871f163505b603f807d012203640a1859911d621643c588ff0e3206741fd816d23f20f74770828f05ba0dc4077831915a632840f1416d812203642cc819d221e2b3a0a1c59911d6213c3d988ff0e3e12642cc88eb10b21e2c42787b311fe1c641fd84f5028647e46c08b0d01de2a720a1c14306321664475884f0f66213476f88ff0e32067420985c50b5a2a442358383028a3b3c2078b33025e42e438a8345049605b20a1c59911fe1c640778b0681b3024403e801701b216641e38b3707ba082414740d980fe01f400b8599078e03642cc88ff0e3203bc5b140d9a3f22cda048c07d0b32005c04880d90286288c47f871f141d050e1fd85990286067447f87ab0e3e1ab417f8ba30be22b8c21d8b4c828716641e383fb0b322e7c5e98edd1d9a17c43d58af505ba2d8c356843a81b301f4048807f0b3203640a181cf144e01ec0c241438b3208ea06cc07f063201f404883ed0b32005c06c819d11fe1c640a180d1070e319469581d905fe108a0ecc3ed064a00042608c1302c70adc291414385fe166447588590f16213c3d983fb0f561ab40ce831907da050c0ec8371042e41a419f8613153d050e475884f0f66213476f88ff0e32067418c83ed0b5a2b1c57c83df03ba0744207838718ca02bc63486a1042503662cc8bd30be2127c5b1409180fe01f42cc801701b223fc38f8143141e0c1c048859911d6213c3d988ff0e3e2aac0a2839d02c61c545ce423b91d6213c18c87b307da27641c38ecf042e34ea0f1c523032209740f141d980322a7c21d8a8682870c641c38c6513aa050c59e40d9944603642cc83c701220764104c377173d076600c8ac281b3166406c85b11edd050e388823a81b302443d9831907da085c1c1833f025e3b3c561407f80fa166447588590f160fec1d9807d0b32005c03f88eb10b21e2c1be88ff0e3e067456d910f16d901fe5bf83fb0b62166419e402d9942082403f8dc6801f0e4417a8233005a003c3ef80d91fc501f603e8a1900fa07640a142ad909a3b7c2ce8a0e85131c7c8c042258816121a10fc21f00c907662cc8017144606744f181d9144e17c40fc8a0283b316c42cc85cb109a3b7c2ce8495141d051641987b30b32141409c81d923d612cc28b414380fa12040a285b10b32171c4268edf0b3a283c0a185b1055a0a2411289d8855b16640c28a26844b21145034213855e0ab41e5827f0432027c1b44143860a0fa40a1840b22a5051600b8a22828716c42cc8017144606742e5884f0f66470400b8a230b3216c42e5884d1dbe16740ce8ae3002e288c0a18599033a166457c85f115a60e34788414387d216642d885cb109a3b7c2ce819d060a050c571407d80fa0be42cc80170b62051411282cb05a20b4c2e3884d1dbe16b42ce821285a70b4c2d88599044d0b465d18bb50b3a1c7c374817711362dcc3c489cb1df62ec2165c5b10b320b2c0ce85c715ba354c42642cb95ce3b745c54225828a0be400b910f0b32089416a85b10b322b9c2028a6f129a17c445e87ab0e3221345a980eb0d5a3b8c7ba8171198d0896574819d1769051603e82f9104216c42cc8225129a21347718edf028a06742ce8ae2828b005c57a85b1028908961f5801705a208942cc85f105960674569428186120a02165c59905950b4600b859917a6067457c429b87d6122a0b1c217083e1b0c1a2407d80fa058c17c88210b5e16642e5884d1dbe16748878b8d0b5a084e0fc8b4480fb058c0e882f90b32005c2d88213176a2ac40c685cd0be22c844278b5305da1ecc20880ff0c1224c413e8b490b0a0b4403e8b70842720840b1c0170b620be42cc8163033a2bac2cc819d0b9621344278edf0f661674109829b15c206345a485f115922b546918ad0842716642e5884f0f66067410985f1061d089617b904e84272a142358b4906063b5c56c41638b6216640b18225176a2b9c0c6894d0be22c844268b531dc631fc7b08b8a82c716c410981631299084e2d88af506f20bdc4a6821310990de62cc837906062f4c4a685f1109e2a6c8bc8b0286f3166476b8bd3129a17c44278a9b20f62d02187c5990b8e213476f859d033a2b8c56982f71dae11fa0f9c9cb1765078e2078ee703e615e40ea81c3032204244498123007e078a17cc599002e292c2d882f9176e172c4268edf0b3a)) (q (ReplayFast.packedGroup 6 0x2d8c04a80b301e6006c5a64223801e291a110c55d002d0626274802081e7478c1c2818903aa03ca0acc76d14f103e616f82e3167503062d68ba30b3a2b0203ac76b00ea008407c80c080a30fb442380510786088a07cc3ed108e01441e1815904421132060c02101820bd402c800f00c1030601085b107be0984274800f08d901865178061139629cc53a910f1272296411d817101f101d63b5802100ea0b0404acef52346033406080948583008416091690b62098427a8b3a858313a48dd83c723f101d601084130b8a0b2c1f789cb0e6a0be43568101221e24e427a87751c220b047318f1f00ea352c10942f9a2620fdc3d542cb80420b2c17ac4e9001e28ba165c2cb09d2166c8b483f70826003c147841d101a1ecc79082af14590b2e16584e7001e2902165c95109ce003c53841f599723c820f2c71f01f3167441d88a6804307d40f28a0705960d7401080f885a315948c640f98b5e280c07c89d885971b142098a0106221db42e2892883cb280c50381f503ca0e7c0108413064e22bc1ae83f70fd61c6438f8835141d07965038a2708260c9c0fa82d1215a05542ae83ef17de288c0f285791de2467c89083f705960b7c4f782d5855a2432169c59d14190b464fa89d912a2139c50e42cf862224a2165c5af1ebd0ace1ee826083eb07d44e142af8b620984106c3dd148107d650381f5001e0834501425d8aaa288a106c76d0b622d5c130889f07be448440489d906ba24346068a2083eb07d44e1420b8b361d3206ec69f01b907d6513812d89ce003a07dc5b902fa1c7c1af40558e96081200cc30917722e04186801906e62e8488782f316ca2f541ed8af70b72098200cc2ff025a07e4096801900a60f6c07d82dd16ca3dc440587e51dbe203459c812d061a2f5456281cb00aa122468280eb1b6104b657b830d025a0bcc5b2412d86762f5207dc30d02dd00661848b8105e60c340b7877500320bfc09690bb1b8640bc0b781f517aa2ee45b283fb221e03ea0facbd517722bdc19d8b64825b0bfc18685ec80f301e441d8f3281f30f7c13040ab8606429204ac0950af615e42b981f5078603e412e80ab025901e62da8078828b16d4167871f02ee0512032c489113100ee032803a8403040c105413fa296227205bc125027e0072047c051011e02da0a4c2fb012e19e48f840f381e6025c0a481c6835308348c34019978e00645dc4151812e054200cc01903ba080417f8097016e2bda00cc1dd03522f540b782b3055e024c15a81cd158a2e8400c8d2f170201c45e842af87e20b1c06881e1055e051c21942b38bda42ec15941a983ba2f542dc8201035203441f881e1028e0b1c04b82b785fe048c13f80fd81fa0092100c77502de43020d4cac507be09845b240f78b72100c0be871f1e66223444e83b5229501464238939078a06040c3809500a203da0a8c2ff016f24e40808181030e014409140198ed20f7c1fd82db06e60c54406801904021e0200cc5b907be16841fd801903520d3c3d0880b016e0494771801d03dd01c60a8807081ff24c407f8181030e0144157409385da08cc4de81b9071e024a159c2f31cda0b9459c40fb87b60b8c7b8880d167241fc5d0409381f603d4049802480e30bb413e8070855f025c1798122829305240ac802480e30d84038429985fe085c1cd843484ff09fc07b42038402080c4004007862e001a147c28f08aa2982147c2e305c228e2144c0bb0fc108ee52c871f14e9019620682330722019483b421d87da087211cc3fb0f621ecc0ff8c86844b0c544d5421387de2fbc0a6810903cd082605d82991619081e16f8373062a081a0f1c771226a270a0eeca7709e6270a0ecc07504e5070e2da8260838329e43b48a62830b28d40aeca75029f34bc52c40df86ea070c5a440d982ee05d456f407f82ba097202ec5b107fe1c7c0ca85710fd5003e016800f038216c400b807f01b215c45e281d9226246ec02e919e81b301fc016800f0382005c5e280a7109a3b7c5e485ad03f22d7203fc02d001e070400b80d922aa180c5e2400f802e00b40078bc5226215c42b780df00fe2bc40a78bad0ed606145bd872103b32e640cac59d02ee0a220c2c76b002e00b45e286e91732017450e414f801e00b406f8571226201fc0a78af080ff005c0168bc502ea19142028ee30aea202c38f8b990e422dec1be8bad0ede01fa007c00f0ed61d9406f802d175a01fc4078a1c80ff0fac1ca802d16f6005c5e283eb15e219143e087f5059e126a007c19501be00b400b818507de07645e280a711fe213c42c871f10661e2c5cc87211786003c03f8b2f23f22d720ecc02d002e07645e24185805a061405388590f160df45bd419581be00b400b8bc5014e213476f859d033a06545c3822515bd065624a8bac81bf46ec0ca876b032a00b400b8abb178a056c05388590f161a5c42787b3169236440ee8b9916f6037c59791f9001e2d7206fc0df0e2a2f0a0eec26515e106568dd81e303ba00b40ca8bad0eca1cca0cac185005a2eb40168abb16f61afc3d887f3059e2e640ca8a1c83c7077401681e305262eb20f1c185014e213c3d9802d15762d245bd41dda37603660168af101b206120ecc19d15e1061600b8bc5005b00b43b58143828606120e1c1371cdd0616016816d8b8a05bc3b291350655058e1f39148813f05dc0ba8adc80f3) (ReplayFast.packedGroup 6 0x372054caeb001e02a402540dd8a621714807851906e21c1c3a986770ad902a61f7876523d2100442487c10f121eb43df883302ea2ecc28288e310861c6450c87d1025e403c28b8519036a0dc423987070ea619dc5d3404b801e02a41fb80f310920994771880b23f2012c4e581ef042e039c4ec404b809606a406e918c81e702a400780f91396061c053884f10b21ecc3c580f30d3e07d454340f98152003c0c680a7109e21643d9878b01e610845798d91150d03ce0c480a995d6012c05481e8811700b403a802101e6022c0ac8a6301f229e41fb85af05c6050e1058a2e81f305644e58a79063629ca045c23d011603e40a191d90fb9050e2d78af907ee0b8c1058a86811703e40f4808a81f3108400740f3805a01d401080f314c60abc53c40f3828608f4079859b030e07a454980f90802477c3ee40f3809603ca0a1c14303e6272c11e81a883e707cc0acc15914c507ce14781430802298c0db89cb14e506de2d78597041a3d7a0d4c40110923b8c426880b009624348f491f91669050e20d80f313960632079c0f3014e21643c5914115d5043e8b2817114ea3b743f581b7173d00b6016810f0352203c511410f80ea00b40d4810f02862f4c0f9829d06ba0c0c1cb842d0eca14a20a1c413044212c40a1410f80ea00b40d4810f09620a442f68bd3166e288c3db868d05c239b4561811f823e468a148c4b10826050e0a18a74821f008403a802d03522bd41498291178a2f4c59b8a2304620e5c56183e50b361abc2d68c8d113205c43d9810f02bd0a4e03a802d0352088614882208463463c5114221846208845e9859b0a510886511918f1585052e42787b3109a3b8c1f2814b03b506a62ae81a9044213a400b426f8b6646342e5884f0f663b745ce8b1b00522aaa110c07500420884273801684430cac2aa91e10b66172c4268edf0195082619681e795f20c6c57941a9805a01d40108fe9063e15540c641098a522be2016c075004204240f3822114462edc1378af5005a0a4c08d9169166e09ec16f8ac303520822149c02d11d22cdc2cc83dd05be1dac355402d805a29d2137c1e704422f1211dc951158508c60078a6c8443079c11041f391d20d720f7ca4104ca2a4a0f6c401053d079e2738108830f166c543412d9ebe082c1b24109847a061c5e9818700ea00840968af502122edc0f38ac28213288c5db81ed11d2468c057810883db003c53a41e785c610042d9820a825b061c511807500422bd42008bb705c604b43ec831b1795061e1108075030e2eec274808d13e6079a0c3c075030e088417181e78b8a1dd4274808d1831067e51a845f150d06362cb8af2831347e4567418780ea15548f4852882632c945318bb3091e2aca096c5b304162b0a084cb3702622f12079c0f305c60b7c56640f395d20b8456540759686008e079802100ea04248ae8109030e166c5698023091a112c5a68d2f0259008e1ae844b0045061e0848ad3089606240c3835d11d22a7a0c4ca9f12ea2d820c3c5970047101469791650fd605c438c80231699052e0978186821346cc569810914062c1c22585b3031a13a45ae4109953e16cc856815512ea3cec5ae8b61160e2d9c057868d05ce15ac5ac41018e0e0afc28a40e982aa052c8d14075940601d45aa810901e6008456980e916c223a454f859b0b66255c2e580b78b360fe42d9884d109e3b8c3d985d103de02dc767407581e615945aa876b004203cc03a8ad316aa0fe48b48a9f16c216cc0e68121035604043628189069615745b18505224e082c15388ff0f56209438e868106f6426c43887f8831316cc5a680cf0b9504b62ae8b6282032d541fc8b0712ae16cc0808b67101620341728ee30f661cb42e881ef016f02dc790407596aa1dac50180f300422b4c5aa83f900ea05541cf812d22c9061e1cb81ed025b05c40af41218b36165c54c40f3968603cc090844b101e280a090ca47004203cc569812d0b660e6454f81210b363ca2096c00f231e280a090cee311b62d34203858c81e703cc084c76b16a903ce523812d004203cc5698b5504ca2a7a079c00f004203cc56987d900ea3b74084807d169904262d985cb10b21e2c080cb5516ce25dc58340f38b8a108450082ce81670f9408740758b2e2d82028c53300090086010805100ea20845aa407594060146028882100e901460288a0680eb01440108b748023170c1f58815002236d2030c84f12190146010806100ea208427a855d0b620e7c079856500a213a41eb8ba9016636542d6859d171902ce2018bb517562c84040c2e1016501d603080750101020e2b58ba68103008450c4075881646b4040874312850186010807501062084080881300c2040600780591565020e010807501062862054c59703e5020e1f38399010628bc0548101081621f41f385c31b6a15cc6b0810701423cec118909f0d29020e205800f01062762080c40b010502a60cf85ab20e602a40f3407580ea0084080800f1042298a080c4e900eb008403a8a1905260caa04ac00f138501d603a859b08063b2c513407580420a4c50c402180ea2d0c010809500ea062411d876b05822a8c04dc1010b86211c49c83b90302061c084812104de026a160c3df0b6209845bc895102a22c3a11dc4f5004102ce2d886af0d1a1b5a04ac0750312003c528407580ea00840c482210446)))) (q (q (q (ReplayFast.packedGroup 6 0x158c400805b000d02c68c685b30b96213c3d989f105b202c405a83e501e6213477181cd064a00040d580f501ce0fe489380c70ba2016c09280cf06f61fec2b182b881cf0c940008f0d0b66172c42787b3161a039c5d640f5a31a16cc2e580f3056a2884460854d016e2862079d18d0b66172c42c878b064a000407989d9158e3c344bb8ab281e746342d985cb109e1ecc4268ee3056a0b644f880b501e628844608135003903ce2d985cb10b21e2c19280011e1a03cc5d98977179d03ce2d985cb109e1ecc4f88135064a000478682d9016a0f9442c878b109a3b8c15a839f01e61aac4bb82dd051a3f141298ba281e7262400e40dd864a157400040d78aba288a00ecf75003a1a6a05cc17d069d02ce2ce8b9c814f165c48685052091000602580010116029c6918812814f0004192804b014e0bb401c808b01ba02cc00b818481670004192804b014e0166176827d00b1029e053808b00020c9402590791025029e00083250096171469180a700f600e467a82ef0ee9029e0458001011a02ca045c00f00020c94025827d014e022c11e808b0eca0004192913f0095022e0078001064a012c13e808b014f1a7c0ab408b80020c940258d230b8a1dd463b85c5064a012c0008d230eea037404580a70a6205d40d18e468117037404580a780020d74192804b000209f4176800f00b303547804001814e000402c800f064a012c2a68812814f016405380d70e4203740078a35070e0c64192804b081a322c3d880b914e1035e02c800f002e02ce06e8184814f01640078461064a012c02c801701ba16c400785cb109a3b7c51a840522ca25040b88719042a0572050c9171015016600083250096153402c88130002016406e83250096153405089cb01e6029a050c05900020284192804b01ba1534053c5b10b96213451a8105146a29045318a5907ba033c47540a18b2e29ca02cc001064a012c2a6805909ea0c9a02cc0d7014e0164192804b021e272c050822d01e90286192804b0002029c06b810f21560fe476e88ff224e45943d5871901d605c43568f3f014202cc507823505ad043e1329169109608b455540d7814e016408789cb23d23b7406b410f80b207a4053840500b20c940258edd0fd6459438c8171042a2e3a073c4fd1431035e855814d0fc61014192804b22ca22f43f5817101d61c6479f8025171e02ce206823f06dd029e06e80b3139606342d880dd00b20c9402585cb10b21e2c5758acf11fe0f7438c8697014d02ce02c80dd15d62a1c0c385b101ba0c9402585cb10b21e2c47f80bf0e32029e0778ae280b30004192854d0095000606e800100b2021e0078159018a16bc1e98a79146a290453183dd05ca0fe47af40598002003c194800101ba031401485af064a012c204800f14e2039c1074029801e28d2000c001047a0004014876507de0c948ce804a800300a4000805913850006059802901ae42ac0a689cb014e1f8c1f781cf000203d4087846e80030c94025840d06320e1c791808700020d041418025047e087c0fb410f81ea3b745c781f3173902ce01489cb014e0c94025813309d202ca07ac5b30b2e47a459a82471739039e1cc8ee31822163452c40d781ae00a48c789c281af00a406b8231231e029c07387210b9e213477188db141d039e8f0819c81af00a48c780a7064a012c2aa81330167478406b40a781ba2be401480dd014e272c0c68aeb159e0b941ee91d6814f00a48c780dd13c500a6192804b00521d940a1823c8053029c53c80a7005202cc5638265177502ce06e8af8814f029c01480dd146a298c5178a4105ca21ea053c0e7016600a420280a7021e2acc07a8ac2821f166c132819d176d039e01480b301ba2bd45438acf15d616bc17283fb041502ce05985b300520c94025840501ce2acc5499169052e25dc555880b020b103418c843c81cf02cc2d9802904ca155409840b3805203745758acf05ca17141fd8775033e07ec5794029805213a44e140a7966e2a4c2cd89448053029c014832500961f0c059859b01ce0a72059c405128a043a053c029064a012c053872b01dd029e2aa826e8053037410681f5159e16c40c38af5150e029c014884f020a1ecc059420d81ba07d40458af483eb15542d880dd0053061c2e5884f0f6600a20f9c3f90b66165c7ad894510b208ac58c40f58fba3b944bb40c5801e005c53a40ad850603d425580c5015907be5618c111555000618c83d100020d020f3cfb3109d076e1cc85f6836f08dc3378274836b3c8c04341a9835e10c20c4c3e50b36076a0bfc3831fc5050e1f3919c81bb0c940fc804b809603740a1832906160e646be414380963fa403a804b01ba270c0a180f30a5229e20a1d18f01f329e406d8a7081e7166c51740dd8042012c03a802d01ba4004007832d08020cac8c7827902ea166c3de40dd805a01d406e84010bfd039e02e8aaa81bb012c010807507ce03748cb81e70e42061c08440dd804200b4045c05d15c500a65438af300522b3a025c08b0ed6022c025802d00ea037407383f71a5e2964390817f145d039e1fb85af14e6165c697870b224e296415d89c3028601f40db40dd809602a60108a348117298c025c02100ea00b4045804b0ed62bac05489cb080205d40f487bc81532bac200804b01522ecc42487c10f5a1efc41988e315661c648f487650272) (ReplayFast.packedGroup 6 0x1c0538517065e0cc419040d78aca2eca05cc09101de2eb2048c55d01222cdc04880d701ce03340778565000e069c2d9859907f203d415386c506e2001c0d385b301722c6c2cc85cd109a1aac16e80f103da3f1458040f18b32001c0d385b301e103d600381a70b6616641fc82a706e216cc2cc85cd109a3b7c00381a70d560b742f683f90b8a03d43ba8ea50ec207b47e286c91609039e04880ef165d035e0278091159d02d62d88124812315740488a23016a03bc8cf80d707260f7409840d7800e019450340918aca16c407781050122035c89883dd01ce07b45b140e7a2620bec1fc85cb054e213406783711f8a2e7a06bd1310d8a0f740738d2f01e204b406b8b60825b0fe41ee829e81e30fe40e6890d0a0a2134402829f224e1eac47f91650946129402d863d01e1039e89886c507ba2f0c1fc81cd121a1414426880503da449c3d588ff014618f40964091820a03bc89883f907ba024414f80e716cd041627a80ef009e0cd42d885cd109a041476f8af907f61b542d687610e322b4c3568200825b1a0435984a710e903be077812d09d227d2096c12d000e13a4503856507f216cc1ee91e10d560a9c8b2912705ba0b7c1b8837302e203ac5018fe3141d04c61fc86ab053e23ac16e828b140504b627480b4824b0fec153410984122b4a077c4e9143102d602789e2803b16cc2cd85cb0a5221347718f75109e1ecc2cd83e503120b6405a81251dc607342028203003903b60278af081d3013c56740d782922e7205cc373017103360038b10818f3ee45d940c18a52007204ec31506e63eaa032ca19019a283a027c56500ca013c5104065809e035c6d682d4809f026c06081f900420f8c032894f0396013c04e89ff13de285420191f904f6081c4068781141a0c4c207818e80cb07e401080c10396013c04e89ff144601944f740c1809e02744e9404f818216c40278fb90f66213c7ad40c19b5a0304063894f1565031e2cb809d0b62172c4268edf1446167455540c18b863bc42d881f900420fec04e859707b60a9c1b989cc813b443c06381f90182208488e81cb004213a404e8b9b16622d7c1038bae813b072c04e80cd162e2d2c4a88b94819b167476882da818f07e401080c1221e2a9c063911d1579031e2ce88a10f160b6c06640c18b2e07e401080c11f721ecc42784e9018e165c47540c1904207e42cb84e9223a443c0608ab115362a3c11d8ab8813b07e48878b511712027469f40cd90422aba063c821018d02065b18b37080619a40408bd2818f001c06380cd03f2211c88e910f07e62eac5908b53076e2e2a066c02103162dc2063c5af009e443c49c817103ca2e1c58991db03bd03062d78f290a623b7c2ce8a9509ea0302032cdad141a0194169409d963e12245c4404f83f20082011c17d03c9001e0118007064a013c010800122aa42b40c34023818e0c940278023013a001c01685af0042172c42c878b23f22baa063c007064a013c01080230002031c3348108818f001c192804f0042278a04ec007064a013c0108ace800f0c94000800718de033404e83250002001c0278023005a16bc29885cb10b21e2c8fc8a1901d2031a066c3250002001c0aa804f004610041cf916502e2057c4fa409d864a00040038155009e008c200839f005a46cc06e809d016310048b2817d0a522e8a04ec15507de10ac12d909e800f0c9400082d101620c940278023005a0334077834b0b5e172c42c878b23f22acc2d785cb109e1ecc13d8287013a02d4200916502f622f40768007181103be192804f004600b405880cd080216bc8b285cb02fa21643c591f9171d033602780ef080e0c641928001073e00b42d780cd0b9503be192804f005a16bc2e58023080245940be80b10002283c0a58aaa816302c40778325009e008c2008b2522d20a7a077c319064a00041cf804f005a0f9c20b80ef121a2cd2077c40706320336645884c81630c940278023005a100407740078e36001a027c325000215940fc8325000202c402780cd031a1574087c5b10b9604164268edf01e72b8c2ce8af481bb47440e340c781e62eda027c0c709ea013a063c0b1064a000463780b1064a000406680dd144616cc15685ca809f0c9400080b1009e03740668ef50b2a041408780c717a5043e1ee832500023bd42ca8090820b2cdc58d832500023bd42ca83f902fa459207ac5ed0eea3a9459b8d2f174611ec58a40c787ba0fe48b286ab02fa031a077d16502fa2c6a066c15507de073c18c840d036a0d0a027c0ef01620c9400091a3019a15740aa87a31e1a17143ba839f1d06389c0d58325012e0bcc655856b06fe071c6f981b708b2420c3ff8e8f1d321e5402740f38b66172c4268ee318222e3a077c0dd1446249c077890d142903be4268ee3182208b45c740e9870a03a2073c3f907ba16cc2e586ab054e039c2fc884c81cf0f742d985cb0d56033c063c2e5174502de4278563016d02c60fc80b1159e02c48c6832500022a4c4fa8b351e1a2c9449982b5016e23aa058c1f901622a1c1f281cb016246340fc83250002278c7868aeb11d623fc1d683fb018e213442787190f660b64077828d15c60d3440040c78b620fec09640b1a31a03cc05885b30b96213477183250002276478682fb15660f7489385d101d605c40bf80cf1555001e2d985cb109e21340e69165117a)) (q (ReplayFast.packedGroup 6 0x1ecc76f884f0b5a3d6c5da83371761013e0278017004a003c2d8802109d2273c02a89d6809f005c012800f00a616c40108a1900aa289a024c04f145d00960128049006201cc4e1404f9f7229ca024c01700421594018802d003a0d744ec8a2100620122012c0170062170c02c804f081636d42b98d61020e270c0c0802502a60072027c01700b200c4030835d009e270a02cc03100b1018600b8021006201cc0328dad1385012e2cd8962809301847dc402380622a1c3c28af4802f005c0188072802f278c00b8023009600c445789c313b2281c02486be80471594011405b8842003a00bc1cf004600c400b805b011a00c400e89c280b7008c210800f0aca270a00bca23066e005a011ca031442016c0188087004600742738094804710142d9803106ba2434011884d03fe00c450789d90306082c50c405b810e139c0188a03012a00748ae8a21006200741f88017144634bc20291e10b6607344868505109e209445e916518121eac41980a30d02016c0bd871d0e3602440aa8a1d1182283c0808342812347840188a1903da0f6c5034087810e278a046c0310c05021e5018087011a288c2428031115e09148f0408d810e00c451380cb0d5e227c646880902ea24344e18a21003a0d6445785f0810f280c51380db143901863d98060802f00c400b808d003900a6018918f005100c60b69001006101a603481a080eb0bbc44a407389d200a202cc05300530164039801f00b20bdc014800f005a29c42d9826b081216cc13e842680e700b40078073148e00b400780f880e7292c02cc4f5005a003c02c802903d603140a7808720de00a202cc02d001e298c016800f00022944016800f018200a402c83db03d90166016822280ab0f6c1304029805a003c51a8821005207e4016800f0152003c00b8939221e05c402a4029805a00a202aca5914c6027453a402d812e01542d980590b3600b400e83030b9a213c3d983e9074a10941f988bd01d60374361812280ab00b400e830307d219a404c8f0f00b2166c02a402d80b200b40488073003a0bb400e827d0b66166c2e680b9109a1034771855d231101ce2ae802d012216cc02c859b0b9a21347718f7500e613d45dd40738b66166c2e6884f0f66213476f91ab00ea24f45a98c5b059a05ec09e8072812300b4053856509d20074176827d056a016404880af0b9d02461ef85b31786253405c8091081a2e72057c3f907be072c05b40a7805a007402c85b30b36173442787b31e423b3c05784f50aca029c0fe812f179e050414c8b82814f213c3d98ecf00ea05045b0402d803a0bfc016801d011e2baa016c5b1003a00b404780590206166c2e6884d1dbe0fec3d586ad095a10342ae80f2805b00740478aeb00b200740478565019e2b4c57c8af307ee029c17185af0e5a00b40a08ada819f00740478af30b62016400e830102362b6a053c3df0b36029c57c40b98b62166c28040b1870a045a02cc4f500b101c62b2822e80b3007402c830307d202c45638059003a0fa418180710163025c06881e102a602060918147016203f2038c08101b601c2040c4e9157501c654f801d00b20fa404c4059819e2acc563805900e2020427491ba810302041ed8a9f05c61aaa040c01d0b66449c2e680eb10b21e2c16d8757155501c600e8151150d0166563808100b2166455180710be201d2038c5b3129a213400e8ee318fe01c40f740599546020402c80750aca46342f84059803a0bb42e280390eea02e402c918d237607ec14e4059803a16cc2e6805902b6024455240b98a62159405c4081803a020454340cf803a0b1c06883f103c2051c04b82b7003903362da819481870fac8d240ab87d202aa060c3d303b9022e0d5808a80970c940254001864a0002016c325005902c6061827e801f06ac00740a78eda0952048c76b019d020e248888e810303fc010401d8aca007202ac31f15a5007600e8055166901ce2d9859b0b96213477180c080ab024402a801d13e9015600e8b3b003a01cc2d9805501060e941f591a50b2e171c0b58b0680ab007403980cd15260f8c02a407381d20076039801d144101ce2b5807280ab165c0a0805480e7020c8d9855d003a020404183a50b2e001c5118a07014e24344268edf0106013c4f18a1b0196110c50182ad143a10240394091a366020a040c01d009e02041f089d90b2e050402a89e2810300740038a0680ab16cc0f385ca803b15740418669012216cc02a85990b8e213476f8083003a035c1408081016202ca040c081010502c604180d70b320a0405880231699024600e80550106013c2d8809101af0fac04cc3a52349024657c809915a501560418669010601548c78091178a020c8c791311786020c8c780d708560bdc5e4852916b9035e041918f00462e62048c08300aa463c0764055810619a400ec08300aa024406b85b3231a039c2e5884f0f663ee400e8bce81cf0e948c68ac7080a101c2d982270b8e2a7c42682f7234a3b8c76f83bb077a1c4c3b080eb0d5a44f206bc5b3231a02e42e5884d109e3b7c3d98fb901662f2a05ccac31556008c55f409180aa001c551801d1705015602780830122042417b9159012e08cc02a4091809e463408740838aba024406b80b90b320244027800715d62dd45db890d109a3b8c6088b8f0726029c2218082814f243442788330a0a) (ReplayFast.packedGroup 6 0xbcc016807500760d54405819706ee00cc2b5802480eb0bcc01680011042003c17f802107ba042c0e1803480e738fc6f581ad1c4101c606c817315dd01be00782e30059009603786c50ad220844238053127213a404d911d07860ee40b78775009617b401281bb037e06f419f8dfb1e6a3b1423b84731d923d34763406f803e01bc357910f127205c4038807314aa155c2af8a6714ca3ccc38f85b50a0a4602039c07500e61da400f806f221e0fdc1718eff00f610644058b9306aa2caa03dc073221e01ea03ac073221e01d403dc377172501d600f9163156e01cc3b4801f00de0fdc46b801f0abe2efa039c821174d01c62b4801e80df20842b4913900de01c42af8a4516a22d7c039910f169501ce3b483fb06ee1674450878b017e065c54c9163160101c603791390aa22d82037c06f0aae44e45b1406f806215a489c8a470a0a1da40669139221e2d32035c7710e65019618482f1140501863168dd70366384a02ec47d15e1016e6398be3035a326a02cc1191042004202ace7d1bd606cc710405380aa157417f8053004a0bfc04b855d00aa13a42b58beb12ce007c27a80710eea05bc74c8df308e63a3a02ac55d1042008c055803b074e00d4181842d0eca34ba029c2c7012e03441f8808103c1006627d80488003000400c404f80020772025c001217501260008bc6808f0004562403b80022e8201cc001179900d60008bd08067000453b402f8b720fe41bb817310963d841d5835a805700ac83482e906ae00bc3248437213200ca017c02b20d20ba41ab8035005e0a9410d83bb046600e41c88274807308cc206825f06ce1944019c285007500be1748828805700bc20683f104fa073c01582e920d208cc1c88199010900be119802f05460ba40dc8033072209b2019c0a5022240a2017c1b9014a0ba4834827d081a00e401782ab0066011c03580e1064610ca017c6890d3a000c017403985d241a40dc823304fa040c052896120c23e8c8148115043240d430e8270806b09f48538f04806300042798bb8805b00045b2402980022f52012c00f000200a43628569003205bc5c08bd1158a0f6c1fd85b5005a2bdc130802516ca0e4c7e2880b1b02024c59c402d80022f442da83db0d8a13a404781f9178e42ec59c828916c900a6000856909ea2f52012c001170200741128ba08047000457b402180022ce200fc00117810076000903a803700045c040178ad200460008a24801f00045dc4007a192000600881f900620074003800100220b1400b800f0b36007c177802100462bac00d8ae2804700c400e800700720042010c01d0002005c018802d000e00446978a0f05de00841ea80b0803f00c400e8001005a278c018801d000200b400f8509002d007e0088031003a001c13e8001058a0fb42e2877519ea33dc1e8400f801e007c5438031003a001c00882ef0002005c0078d2f00461a7c34880b11555008e018801d0002005c697800700220bbc016800f05520084555401f801e2a1c018801d000e000400882c5001e171400b8d2f0eea31dc555401d806201cc503803100e600c400e85650b62007c2cd8024803f007400f8565001e00c45178aab00ba097200fc01f0046166c01885b1004b172c42787b30d7e270a00fc01f002200c42d880350052166c02483fb075a23fc10580250f5501262cd85b10062172c42787b30d7e298a01ac565003900a600788af0052273a00ec00f0062463400e85b10b9621344278edf0f66008c0258fb90165008e00789d8803b003c8c680310b62172c42787b300461afc024800f231a00c4008801d003e00d4018800f231a16c42e5884f0f66031c011c0231446003c8c6802900222acc3e1819b150d008e007918d00522afc298804f001e463401885b10b96213c3d9884d106e3b7c77180110a0a012455986450046059c29c8b4e809f003c8c6801100620074027803587f600d43d5404f80620074007801111de2aca025c017001e00c42cd85cb109e1ecc0c98c5a80530fec1ed85b1002200c447f80b50f563d7c012c71906e21ab416e81c4803f00c400888ef0039003e00f8025001e01540298010803f015401480250116012c0278fd100b2007c00880310b620fec47f87ab016a3d7c38c86ad06e20ddc16e81c516d901662cb8b7c80ab012c012808b140d014e06980ad0e6a2a3414a404b8062009400f837d0906204200fc01f0095013e02d80248097286401284e9001d007e00f8010806b1ab4834402f84fa1034015806b05de09f4206802b00ea090401a806f05550096018807313860044018801d005e278c00b80311a5e00440e7801d09960094503807b141d00960188011003a00bc4f1801700620074008906f00c90086177821c802f00c400e802d06b9004600b804b1042013c012800f0b62004401081d1006227243c286bf14461ecc19b884f1eb627fa025c04f004a003c0088017004207440188053066e01540188b5315360fec0254055804200c43c280731391014e0278011024200940078017004213a401889f913920fec4b1404f802e01645018011804a003c2738025001e16c400b802103a200c4027801110420154511833700a61afc3d887b31dbe213c2d6838a80a722bc0294055915e00c43c280538be2275a027c025001e100c2d8801700420744018804f0b361e1435f89630f62))) (q (q (ReplayFast.packedGroup 6 0x2a400040459292000201dcdf5000100e62b08000806b157c00040338ab20002018c557000100be2dd8000805b168c000402b89f20002014c7710001009e2eb8000804b175400040238ad20002010c351042100762728000803700042eb800300220f2421484f3011900462788000801f13cc000400795d61da457c40038ace00060428023001e0044010808f08120074001802500f6001c000801b0076343418a8375045243e2010c02d00560124042802300f600a400391ab11321ecc00e801b001e000c01281ab0022017c14d910d008d007601783990022000476b807b1db2009c0108003003a085c0228db6804f000c008800101aa3c041e28ed9001d0086493800e800701ec008800309d2012a001c01109d2003c0198011011e01ec2f680010006040c01281ab000e13bc01380350062030c0298039077a030489e84cf09b2008408e851d00a9008600880010066040c09182490d460082029c033234a004201ac011001e076c019c033015a00b403d8029004200940d5800700a6011c1f2809100be015c203838d02ea0274395803480a700b403d802900420b84008800100f6463c04340338826003a012c0250066003c0088001214a0f6404a808f080e0e4c03d800700520214011802100a600b42dc827b0d5e027438c8093045201aa012c06f006600740088001074e025c13a822900ea025403d8029010a008c01d803500a600940164075801e0044000801d074e025c13a82291e1a01ec0038085004600ec01a801b062a03ea037c55d006501ae00e80110002025c102405780f6001c014808500ae008a02fc07b000e00a404280230066031c02bc3f50059014e03d802900420b84016401d803a00c61d1800e803b003c008800120e900663929076801f021400880010062008c017801b001e0064040803b003a1b14052884b0eea00cc029802105ca0e9c75c4019802213d40088031000200a4003877500be006402b405f8eea00bc00380290036003c04280230b720044018800104c200b4081805f00af00841728e74805f021401185b9002200c4017807b0052001c03a807d045a0084159802c805f004401883fb010a008c000808100761b140528775005e00cc1cf805300420b946c080a11d7100be04080a50076021401185b9002200c400080c700ae00bc646806f045210e2032c5050499005e008855f002e283c008856900d601940eb8169032600443b8914907d203944b285ed017637fa035c09b002e283a032c0170192283a00bc0110abe28840328017009d0196008806500d6281c0a280e280cb005c02780df073200448a88773144e0194357807901c5037e00b8a1d0b42013c50389e302e6037a074c883203d02ee50e89d9017627d2073c7511bc5034671e80b11c71026e068801080b3016404d89e281c7155c511409b802246e402785d702c600445078557013503866f080e11ccd003e1ed800e808b10bc022400b9bea464c1e4800a808b0ee48a1400b808a13cc27285bb097a038c28e800a81c302cc73440dd9bd63a240598e9281b737cc74780b31d3103666f68e95016a02cc74e8e8b0abe47ca000c4f30001035e55f813701a72df409c8aa281a31dc40b140cf870e18ca066ce791cee02c473d407580ea00640238021004608b42dc83df005a09844a8802909ce012200cc01900eb443c0084019803200ae274801080330064015802c8033008c1fd804707be01242d0823900220064029812f0066258c03a801a81971bfc3a940c986160322063c02302e600ea01cc033003600e401d804707c636343d88ee319f20242062c1e3006503061dc9016817f02fc6f28de90162379a05cc36d017102fe05f8e8701663a4205fc0b5003e3a1205cc96706d502de2ae825880ff39fc6f681b11c81009635780f680030bcc2748049017e104c01280b700020bfc060807f0171030605f802d018a02dc01191f910163b7c8d5830d005102fe1848030804b02fc0128080817f0c2405b80c50182100403d80290062031c05f8196818f000405b84e90612031403d80310052012401d83770066047c0bc8046818b0bfc01040c185e600b205fc80b1dbe46aa05cc031005a00844a88046816f0c34003407f881e075410985790ae63b9c0c8811300fd0176072805c803f11dc00f40b588ea007a059c473003d02c6238801e815f117400f40ad80622862055c54b056100fe2d28ff3007e224a054c55f0baa174c878409ba276288c05480ab02c2026c3578079144102ae05580a9144602b435784f1170502b603c855f140902ae511871f0b72099a054c77107d640340548a230e3e16e41fe88e304ce157c59f40a980ca454204dc4f1144d01762f6809b1c0e017457c40a7803e072474740a58d8a001e0b78765000d028e221801e813b16e40e686af2356178c170889d0fce0b0a00fca1b09e6007a04dc2eb13c1026631681a900c1025602980108127100c09f876281230214011407180e203645cb408f85ee023c3b88fca811f0e24119808f0e32102417b904f085a40541de876502e21f7c4fe80eb03e2008a047c38d081a124c8d24025804a008a046c0270117289c3b48a18810f17b40258e6c810b00440128081805201ee27a801080eb0e0c2c5402583f2208400786c5004a01bc3b48928804b208400783fb0ed20bfc01083dd05ba) (ReplayFast.packedGroup 5 0xa400c80bf1cee39e405980e68033003c001803100463da4006862320c6074400c84d1003600940178027006200d401940198062008c001800f1ed2188c0e8800d20c600dc2078025005e00d412b801909a2017a014c029000600c40118035005a00e401d801d009e196c04c403b80360094017862308ae114c2f784bb007900e600d8025005e009c0148003006200d401d840f0ae63f540218039097600ca01cc01b09a200e2021c003006a01aa01dc003006a01ac0118003001e00bc01d8043067100ee0138003006a43a4018802304e609dc022803b20ce0d4c121804c8077009c3cf803b0ea501161648044808307440d183bf079a0cfc64d8c7319861de4668402b801e288c64d805119b900a60e981d1000600d48748031004600a43118069034247cc0ec4029804602f400180350052018c02d804e8053002400e8452802f01b483689670081002e70d8e1d01663752000c029085a0bc40118001006a00c40018029002e012c216800b048609443a9802b00770074437402b800602fa005c01d0002006c012802f0062008c01a800b2122102c01584d10a7e02ac83b83ae801700d40118031000600a400080170096188c0d1845300161cf405f4017885a003c127806e800300a4216800f0046000c00e800104b60bf4865803b00ba005c09783e7068e0f0c8684017801e00a401a80230006031400e8001085a0bf4865803b00aa0172000c02900460314216800f0132005c0e7805905fa000200bc00f003a005c4ec405d805210b4007800300460bf401a80e90062288c01190cf235e031400e8e1302ea0172037c025005e3da401b8623001602ac015404b80362bec025405581a60c9409d80d6809b3bbc3a940338b26147c05587528057074484884d100a5007e00f8deb00560152016c01b004a00bc870804d0a4e130c25d808300a617bc01681290066143a02ace93016a3a6a015c02b003e0372015c621004e400c01a80230ea2114402a802b018a0704752406b8c4200742284039804a00bc2c9806b0c3217bc228402d809a04a444989ec803f00b401c801f1bd5012e012807700de01cc0d5804a803f007c74d4039804e00e475284d51e9a008c3a8873d018a0a8403f40398022003c0458ea4805b33947448039003a0964016851b00e700bc2668052807300e42a2801d21c201ca01cc01d009e00e405b406f804a00bc7ed84cd00a6013c01c853e80cb028c032406b805a00bc28d805280bf14fc02940579c3e38740588e1a80a7164c00dc3c1003500fe1a486dd001a00fa025c12b09ae15247ee400ba292101c76d400180160002024c0d9000100fe01f8000808f)) (q (ReplayFast.packedGroup 4 0x13340398883002a011c38183ef22be30a2004c0070046013c00480991936002e00d8025005e009c0188035099a01cc02381292342032a004c007000600c4011803500da02e40078025218a0d2400b825b001a01046bb8072800f00440008031001e288c01380090046013c0148003001605d400c80bf019a029c0d78057218a019c8338006803300c40078a230046013c00581770022002401a87470e7a00ac00285331cf206bc0d88e1d1bce00b412b90c51d260dac00a806720ce2e8c131826900e21e9c23d400b804e00240148001000600d471c8e3b1c6e391c05980d11bae1cf4002826904ae38d4719836b082a0082004c0230062002c0148003003202fc39e8005004e036c00f84d1099e410c00487590091007e008800b0052000c00c80bf0e8e049c00d8025005e003c0118031006a00cc0e7802d00a6011c00f8703006e00540b28964806f2cf46df83ef184a225c7c290428067004400580290006006405f87470e7a049c012802f001e00040188023006a220c0b48fdd0342069418e8b3d021a033c50080e0805b006c018861d22561a843428046801700b401180030052013c00c80bf0e8e00c40078a23001606cc6f78de71bca02bc39e80050df20cbc38688870f0e21fc7758023009e06cc15e80891bba092c6ef402d8006) (q (ReplayFast.packedGroup 2 0x56027800f144605dc0ba806d017200fc26b906715e601c404f806514fd002e0088009000e008c02780990016004e66881b117c5004600380030046012a004c0070046013c0018031006a00248368f87004a006c00881cf11060182008c009001b001c00180311f0e004c83687470046013c01a800f0132) (ReplayFast.packedGroup 1 0x310002003c511873f000a1c7c1c88a0e80030074012801b002200240038023009e00040018031006a0054009800d0015)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30184 : (runProg 6 (evenMask 217) (s30184,get4 s30184 0) p30184).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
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
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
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
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h62 h63 h80 h84 h103 h104 h108 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s30184 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3589,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4822 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1567 29),Z6010,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2517 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z163 u8 8),Z3843,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u93 Z1077 93),Z5062,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1847,Z6192,Z1847,Z1847⟩,⟨(R u49 Z2693 49),(R (R Z7442 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u103 Z335 103),Z4200,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u84 Z1240 84),Z5424,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u104 Z2076 104),Z6358,(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u113 Z2933 113)⟩,⟨⟨Z539,(R (R Z4508 u62 62) u126 126),Z539,Z539⟩,⟨Z1440,(R (R Z5645 u62 62) u126 126),Z1440,Z1440⟩,⟨(R u109 Z2317 109),Z6550,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,(R (R (R Z4887 u8 8) u62 62) u126 126),Z926,Z926⟩,⟨(R Z1632 u16 16),Z6048,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2551 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3886,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1134,Z5123,Z1134,Z1134⟩,⟨(R u104 Z1863 104),Z6242,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2781 u126 126),(R (R Z7478 u16 16) u80 80),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u104 Z398 104),Z4319,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R u93 Z1293 93),Z5458,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2173 108),Z6408,(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R Z3023 u60 60)⟩,⟨⟨Z560,(R (R Z4614 u62 62) u126 126),Z560,Z560⟩,⟨(R u84 Z1456 84),(R (R Z5700 u62 62) u126 126),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2338 45),Z6590,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3733,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z980,(R (R Z4964 u62 62) u126 126),Z980,Z980⟩,⟨Z1712,Z6102,Z1712,Z1712⟩,⟨(R u49 Z2588 49),(R (R Z7303 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z275,(R (R (R Z4041 u8 8) u62 62) u126 126),Z275,Z275⟩,⟨Z1167,Z5179,Z1167,Z1167⟩,⟨(R u104 Z1962 104),Z6292,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u103 Z2832 103),Z7696,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z478,Z4381,Z478,Z478⟩,⟨Z1355,Z5515,Z1355,Z1355⟩,⟨(R u108 Z2220 108),Z6452,(R u108 Z2220 108),(R u108 Z2220 108)⟩,(R u124 Z3089 124)⟩,⟨⟨(R u108 Z606 108),(R Z4740 u8 8),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u93 Z1488 93),(R (R Z5781 u62 62) u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2421 109),Z6680,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3794,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1030 84),Z5008,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1789,Z6148,Z1789,Z1789⟩,⟨(R Z2649 u60 60),(R (R Z7421 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z295,(R (R Z4115 u62 62) u126 126),Z295,Z295⟩,⟨Z1205,Z5254,Z1205,Z1205⟩,⟨(R u103 Z2029 103),(R (R Z6326 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u104 Z2874 104)⟩,⟨⟨Z504,Z4424,Z504,Z504⟩,⟨Z1394,(R (R Z5570 u62 62) u126 126),Z1394,Z1394⟩,⟨(R u108 Z2281 108),Z6494,(R u108 Z2281 108),(R u108 Z2281 108)⟩,(R u63 (R Z3235 u61 61) 63)⟩,⟨⟨(R Z718 u80 80),(R Z4775 u8 8),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1505 29),Z5968,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2495 49),(R (R Z6781 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4838 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1581 93),Z6018,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2522,(R (R Z6944 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3854,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1091,Z5089,Z1091,Z1091⟩,⟨(R u104 Z1851 104),Z6200,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2734,(R (R Z7448 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z343,Z4211,Z343,Z343⟩,⟨(R u84 Z1244 84),Z5431,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u109 Z2116 109),Z6366,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R (R Z2968 u60 60) u62 62)⟩,⟨⟨Z544,(R (R Z4545 u62 62) u126 126),Z544,Z544⟩,⟨(R u84 Z1444 84),Z5656,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2322 109),Z6558,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3651,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z936,Z4907,Z936,Z936⟩,⟨(R Z1655 u80 80),Z6058,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2555 113),Z7237,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3978 u8 8),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1142,Z5132,Z1142,Z1142⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6252,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2785 u126 126),(R (R Z7486 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u65 Z441 65),Z4332,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1318,Z5469,Z1318,Z1318⟩,⟨(R u108 Z2178 108),Z6416,(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u124 Z3034 124)⟩,⟨⟨Z564,(R (R Z4667 u62 62) u126 126),Z564,Z564⟩,⟨(R u29 Z1468 29),Z5718,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2362 109),Z6598,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3741,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1018 84),Z4979,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1735,(R (R Z6112 u16 16) u80 80),Z1735,Z1735⟩,⟨(R u113 Z2602 113),Z7320,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z282,Z4050,Z282,Z282⟩,⟨Z1180,Z5210,Z1180,Z1180⟩,⟨Z1969,(R (R Z6300 u16 16) u80 80),Z1969,Z1969⟩,⟨Z2844,Z7836,Z2844,Z2844⟩⟩,⟨⟨Z488,Z4385,Z488,Z488⟩,⟨Z1359,Z5523,Z1359,Z1359⟩,⟨Z2230,Z6460,Z2230,Z2230⟩,(R u124 (R u108 Z3094 108) 124)⟩,⟨⟨Z618,(R Z4754 u8 8),Z618,Z618⟩,⟨(R u93 Z1492 93),(R (R Z5812 u62 62) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),Z6692,(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3800,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1034 84),Z5017,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u103 Z1809 103),Z6158,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R (R Z2653 u20 20) u60 60),(R (R Z7425 u16 16) u80 80),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z299,Z4134,Z299,Z299⟩,⟨(R u84 Z1228 84),Z5264,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u104 (R u103 Z2060 103) 104),(R (R Z6334 u16 16) u80 80),(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,(R u104 Z2880 104)⟩,⟨⟨Z508,Z4442,Z508,Z508⟩,⟨Z1409,Z5592,Z1409,Z1409⟩,⟨(R u124 (R u108 Z2287 108) 124),Z6512,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,(R u63 Z3273 63)⟩,⟨⟨Z722,(R Z4802 u8 8),Z722,Z722⟩,⟨(R u93 Z1528 93),Z5976,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2505 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z905 u20 20),(R Z4849 u8 8),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1593 93),Z6026,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2526 49),(R (R Z7081 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3868,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1107,Z5098,Z1107,Z1107⟩,⟨(R u108 (R u104 Z1855 104) 108),Z6218,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R Z2756 u62 62),(R (R Z7455 u16 16) u80 80),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z380,(R (R Z4246 u62 62) u126 126),Z380,Z380⟩,⟨Z1251,(R (R Z5441 u62 62) u126 126),Z1251,Z1251⟩,⟨Z2136,Z6382,Z2136,Z2136⟩,(R u124 Z2976 124)⟩,⟨⟨Z550,Z4556,Z550,Z550⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5668,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u109 Z2326 109),Z6566,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3707,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z960 u20 20),Z4923,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6080,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2574,(R (R Z7293 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z255,(R Z3998 u8 8),Z255,Z255⟩,⟨Z1146,Z5142,Z1146,Z1146⟩,⟨Z1924,Z6260,Z1924,Z1924⟩,⟨(R u63 Z2805 63),Z7567,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z460,Z4356,Z460,Z460⟩,⟨Z1327,Z5488,Z1327,Z1327⟩,⟨Z2189,Z6432,Z2189,Z2189⟩,(R u124 Z3080 124)⟩,⟨⟨Z573,(R (R Z4702 u62 62) u126 126),Z573,Z573⟩,⟨(R u29 Z1474 29),Z5734,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6658,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3451⟩⟩,⟨⟨⟨Z88,Z3760,Z88,Z88⟩,⟨(R u84 Z1022 84),(R (R Z4989 u62 62) u126 126),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1759,Z6122,Z1759,Z1759⟩,⟨(R u113 Z2612 113),Z7342,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z287,Z4070,Z287,Z287⟩,⟨Z1195,Z5223,Z1195,Z1195⟩,⟨(R u104 (R u103 Z2007 103) 104),(R (R Z6306 u16 16) u80 80),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,Z2853⟩,⟨⟨Z495,Z4400,Z495,Z495⟩,⟨Z1369,Z5535,Z1369,Z1369⟩,⟨(R u108 Z2269 108),Z6476,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u124 (R u108 Z3098 108) 124)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4759 u8 8),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1496 93),(R (R Z5855 u62 62) u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u44 44),Z6704,(R (R (R Z2461 u16 16) u40 40) u44 44),(R (R (R Z2461 u16 16) u40 40) u44 44)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3818,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1038 84),(R (R Z5027 u62 62) u126 126),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1821,Z6172,Z1821,Z1821⟩,⟨(R u124 Z2665 124),(R (R Z7431 u16 16) u80 80),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4143,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u84 Z1232 84),(R (R Z5283 u62 62) u126 126),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u104 (R u103 Z2064 103) 104),(R (R Z6342 u16 16) u80 80),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,(R u104 Z2885 104)⟩,⟨⟨Z512,Z4470,Z512,Z512⟩,⟨Z1413,Z5602,Z1413,Z1413⟩,⟨(R u45 Z2298 45),Z6522,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u124 Z3309 124)⟩,⟨⟨Z750,(R Z4807 u8 8),Z750,Z750⟩,⟨(R u93 Z1534 93),Z5986,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2509 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3633,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z921 84),(R (R (R Z4857 u8 8) u62 62) u126 126),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1628,Z6038,Z1628,Z1628⟩,⟨(R u49 Z2531 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3882,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1116,Z5108,Z1116,Z1116⟩,⟨(R u108 Z1859 108),Z6228,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2764,(R (R Z7460 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨(R u104 Z389 104),Z4314,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R u93 Z1281 93),Z5448,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2159 u44 44),Z6392,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z2999⟩,⟨⟨Z556,(R (R Z4584 u62 62) u126 126),Z556,Z556⟩,⟨(R u124 Z1452 124),(R (R Z5678 u62 62) u126 126),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2331 45),Z6582,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3718,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z970 84),Z4955,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6088,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2578 49),(R (R Z7297 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z266,(R Z4010 u8 8),Z266,Z266⟩,⟨Z1155,Z5159,Z1155,Z1155⟩,⟨(R Z1950 u40 40),Z6278,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u103 Z2819 103),Z7642,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z472,(R (R Z4364 u62 62) u126 126),Z472,Z472⟩,⟨Z1348,(R (R Z5501 u62 62) u126 126),Z1348,Z1348⟩,⟨(R Z2212 u44 44),Z6444,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u124 (R u108 Z3084 108) 124)⟩,⟨⟨Z593,(R (R Z4715 u62 62) u126 126),Z593,Z593⟩,⟨(R u93 Z1484 93),(R (R Z5745 u62 62) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6668,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3764,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1026 84),(R (R Z5000 u62 62) u126 126),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1763,Z6132,Z1763,Z1763⟩,⟨(R u113 Z2616 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z291,Z4084,Z291,Z291⟩,⟨Z1199,Z5243,Z1199,Z1199⟩,⟨(R u104 (R u103 Z2011 103) 104),(R (R Z6312 u16 16) u80 80),(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,Z2867⟩,⟨⟨Z499,(R (R Z4414 u62 62) u126 126),Z499,Z499⟩,⟨Z1380,(R (R Z5549 u62 62) u126 126),Z1380,Z1380⟩,⟨(R u108 Z2275 108),Z6484,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u63 Z3216 63)⟩,⟨⟨(R Z693 u16 16),(R (R (R Z4766 u8 8) u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1500,Z5958,Z1500,Z1500⟩,⟨(R u49 Z2490 49),Z6766,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3826,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1042,(R (R Z5052 u62 62) u126 126),Z1042,Z1042⟩,⟨(R (R Z1839 u40 40) u44 44),Z6180,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u124 (R u84 Z2672 84) 124),(R (R Z7435 u16 16) u80 80),(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨Z331,Z4164,Z331,Z331⟩,⟨Z1236,(R (R Z5308 u62 62) u126 126),Z1236,Z1236⟩,⟨(R u104 Z2070 104),Z6350,(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R u49 Z2895 49)⟩,⟨⟨Z524,Z4487,Z524,Z524⟩,⟨Z1425,Z5621,Z1425,Z1425⟩,⟨(R u109 Z2313 109),Z6534,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3318⟩,⟨⟨(R Z774 u80 80),(R Z4815 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1556 29),Z5994,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2513 113),Z6850,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3591,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4824 u8 8) u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6012,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2518 113),(R (R Z6934 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3847,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u93 Z1082 93),Z5064,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1848,Z6194,Z1848,Z1848⟩,⟨(R u113 Z2708 113),(R (R Z7443 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 Z336 103),Z4204,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1241,Z5425,Z1241,Z1241⟩,⟨(R u104 Z2082 104),Z6360,(R u104 Z2082 104),(R u104 Z2082 104)⟩,(R u113 Z2939 113)⟩,⟨⟨Z541,Z4516,Z541,Z541⟩,⟨(R u84 Z1441 84),(R (R Z5648 u62 62) u126 126),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2319 109),Z6552,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z927,(R (R (R Z4892 u8 8) u62 62) u126 126),Z927,Z927⟩,⟨Z1639,Z6050,Z1639,Z1639⟩,⟨(R u113 Z2552 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3922,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1138,(R (R Z5125 u62 62) u126 126),Z1138,Z1138⟩,⟨(R u45 Z1879 45),Z6244,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2782 u126 126),(R (R Z7481 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z400 u80 80),Z4322,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u93 Z1299 93),Z5460,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u108 Z2175 108),Z6410,(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u124 Z3028 124)⟩,⟨⟨Z561,(R (R Z4615 u62 62) u126 126),Z561,Z561⟩,⟨(R u124 (R u84 Z1457 84) 124),(R (R Z5703 u62 62) u126 126),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 Z2356 109),Z6592,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z988,Z4970,Z988,Z988⟩,⟨Z1723,Z6106,Z1723,Z1723⟩,⟨(R u49 Z2589 49),(R (R Z7304 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z276,(R (R (R Z4042 u8 8) u62 62) u126 126),Z276,Z276⟩,⟨Z1170,(R (R Z5181 u62 62) u126 126),Z1170,Z1170⟩,⟨(R u104 Z1963 104),(R (R Z6294 u16 16) u80 80),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R Z2835 u127 127),Z7735,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z480,Z4382,Z480,Z480⟩,⟨Z1356,(R (R Z5519 u62 62) u126 126),Z1356,Z1356⟩,⟨(R u108 Z2223 108),Z6454,(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u124 (R u108 Z3090 108) 124)⟩,⟨⟨(R u108 Z607 108),(R (R (R Z4749 u8 8) u62 62) u126 126),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u93 Z1489 93),(R (R Z5800 u62 62) u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6685,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3795,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1031 84),(R (R Z5010 u62 62) u126 126),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1791 u39 39),Z6150,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R Z7422 u16 16) u80 80),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z296,(R (R Z4116 u62 62) u126 126),Z296,Z296⟩,⟨Z1210,(R (R Z5256 u62 62) u126 126),Z1210,Z1210⟩,⟨(R u104 (R u103 Z2057 103) 104),(R (R Z6328 u16 16) u80 80),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,(R u104 Z2876 104)⟩,⟨⟨Z505,Z4426,Z505,Z505⟩,⟨Z1406,(R (R Z5575 u62 62) u126 126),Z1406,Z1406⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6496,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R Z719 u80 80),(R (R (R Z4782 u8 8) u62 62) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1506 29),(R (R Z5970 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2496 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4840 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1582 93),Z6020,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2523 49),(R (R Z6945 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u84 Z173 84),Z3857,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1095,Z5090,Z1095,Z1095⟩,⟨(R u108 Z1852 108),Z6210,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2744,(R (R Z7449 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨(R u103 Z344 103),Z4227,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u84 Z1245 84),Z5434,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u109 Z2121 109),Z6368,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R Z2969 u60 60) u62 62)⟩,⟨⟨Z545,(R (R Z4546 u62 62) u126 126),Z545,Z545⟩,⟨Z1445,Z5657,Z1445,Z1445⟩,⟨(R u109 Z2323 109),Z6560,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3656,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z957 u20 20),Z4911,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1656 u80 80),Z6062,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2556 113),Z7256,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3980 u8 8),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1143,(R (R Z5136 u62 62) u126 126),Z1143,Z1143⟩,⟨(R u109 Z1906 109),Z6254,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2786 u126 126),(R (R Z7487 u16 16) u80 80),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u65 Z447 65),Z4334,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1321,(R (R Z5471 u62 62) u126 126),Z1321,Z1321⟩,⟨Z2179,Z6426,Z2179,Z2179⟩,(R u124 Z3035 124)⟩,⟨⟨Z565,(R (R Z4668 u62 62) u126 126),Z565,Z565⟩,⟨(R u29 Z1469 29),Z5719,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2364 109),Z6600,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1019 84),Z4980,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1736,Z6114,Z1736,Z1736⟩,⟨(R u113 Z2603 113),Z7323,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z283,Z4062,Z283,Z283⟩,⟨Z1181,Z5211,Z1181,Z1181⟩,⟨Z1975,(R (R Z6301 u16 16) u80 80),Z1975,Z1975⟩,Z2845⟩,⟨⟨Z489,Z4386,Z489,Z489⟩,⟨Z1360,Z5525,Z1360,Z1360⟩,⟨Z2231,Z6470,Z2231,Z2231⟩,(R u124 (R u108 Z3095 108) 124)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4755 u8 8),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1493 93),(R (R Z5841 u62 62) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2458 u16 16) u44 44),Z6696,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3811,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1035 84),Z5022,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1811,Z6160,Z1811,Z1811⟩,⟨(R (R Z2654 u20 20) u60 60),(R (R Z7428 u16 16) u80 80),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z300,Z4136,Z300,Z300⟩,⟨Z1229,(R (R Z5266 u62 62) u126 126),Z1229,Z1229⟩,⟨(R u104 (R u103 Z2061 103) 104),(R (R Z6336 u16 16) u80 80),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,Z2881⟩,⟨⟨Z509,(R (R Z4462 u62 62) u126 126),Z509,Z509⟩,⟨Z1410,Z5594,Z1410,Z1410⟩,⟨(R u124 (R u108 Z2288 108) 124),Z6516,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,(R u63 Z3274 63)⟩,⟨⟨Z724,(R Z4803 u8 8),Z724,Z724⟩,⟨(R u93 Z1529 93),Z5978,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2506 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z906 u20 20),(R Z4850 u8 8),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1606,Z6030,Z1606,Z1606⟩,⟨(R u49 Z2528 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3875,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1108,(R (R Z5100 u62 62) u126 126),Z1108,Z1108⟩,⟨(R u104 Z1856 104),Z6220,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2757,(R (R Z7456 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨Z382,(R (R Z4247 u62 62) u126 126),Z382,Z382⟩,⟨Z1254,Z5443,Z1254,Z1254⟩,⟨Z2156,Z6384,Z2156,Z2156⟩,(R u124 Z2987 124)⟩,⟨⟨Z551,Z4568,Z551,Z551⟩,⟨(R u124 Z1449 124),(R (R Z5670 u62 62) u126 126),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2328 109),Z6568,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z967 84),Z4924,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6082,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2575,(R (R Z7294 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z256,(R Z4002 u8 8),Z256,Z256⟩,⟨Z1147,(R (R Z5146 u62 62) u126 126),Z1147,Z1147⟩,⟨Z1931,Z6270,Z1931,Z1931⟩,⟨(R Z2810 u39 39),Z7576,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z465,(R (R Z4361 u62 62) u126 126),Z465,Z465⟩,⟨Z1341,Z5490,Z1341,Z1341⟩,⟨Z2209,Z6434,Z2209,Z2209⟩,(R u124 (R u108 Z3081 108) 124)⟩,⟨⟨Z579,(R (R Z4703 u62 62) u126 126),Z579,Z579⟩,⟨(R u29 Z1475 29),(R (R Z5736 u62 62) u126 126),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2386 45),Z6660,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3761,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1023 84),Z4991,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1760,Z6124,Z1760,Z1760⟩,⟨(R u113 Z2613 113),(R (R Z7399 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z288,Z4074,Z288,Z288⟩,⟨Z1196,(R (R Z5233 u62 62) u126 126),Z1196,Z1196⟩,⟨(R u104 (R u103 Z2008 103) 104),(R (R Z6308 u16 16) u80 80),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,Z2855⟩,⟨⟨Z496,Z4406,Z496,Z496⟩,⟨Z1370,Z5536,Z1370,Z1370⟩,⟨(R u108 Z2270 108),Z6478,(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u124 Z3100 124)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4761 u8 8),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1497 93),(R (R Z5858 u62 62) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u108 (R u104 Z2466 104) 108),Z6712,(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1039 84),(R (R Z5040 u62 62) u126 126),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1822,(R (R Z6174 u16 16) u80 80),Z1822,Z1822⟩,⟨(R u84 Z2667 84),(R (R Z7432 u16 16) u80 80),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z328,Z4144,Z328,Z328⟩,⟨(R u84 Z1233 84),(R (R Z5296 u62 62) u126 126),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u104 (R u103 Z2065 103) 104),(R (R Z6344 u16 16) u80 80),(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,(R u104 Z2886 104)⟩,⟨⟨Z518,Z4471,Z518,Z518⟩,⟨Z1414,Z5604,Z1414,Z1414⟩,⟨(R u45 Z2299 45),Z6524,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3310⟩,⟨⟨(R Z771 u80 80),(R Z4809 u8 8),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1553,Z5988,Z1553,Z1553⟩,⟨(R u113 Z2510 113),(R (R Z6792 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3635,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z922 84),(R (R (R Z4866 u8 8) u62 62) u126 126),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1629 u16 16),(R (R Z6042 u16 16) u80 80),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2532 49),(R (R Z7192 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3883,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1119,Z5109,Z1119,Z1119⟩,⟨Z1860,(R (R Z6234 u16 16) u80 80),Z1860,Z1860⟩,⟨Z2770,(R (R Z7474 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z391,Z4315,Z391,Z391⟩,⟨(R u93 Z1286 93),(R (R Z5452 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 Z2164 108),Z6398,(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R u63 Z3011 63)⟩,⟨⟨Z557,Z4595,Z557,Z557⟩,⟨(R u84 Z1453 84),Z5687,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2333 45),Z6584,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z971 84),Z4956,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6090,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2579 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z267,(R Z4012 u8 8),Z267,Z267⟩,⟨Z1158,(R (R Z5163 u62 62) u126 126),Z1158,Z1158⟩,⟨(R u104 Z1951 104),Z6280,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2820,Z7686,Z2820,Z2820⟩⟩,⟨⟨Z475,Z4374,Z475,Z475⟩,⟨Z1350,(R (R Z5504 u62 62) u126 126),Z1350,Z1350⟩,⟨Z2215,Z6446,Z2215,Z2215⟩,(R u124 Z3085 124)⟩,⟨⟨(R u108 Z595 108),(R (R Z4716 u62 62) u126 126),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u93 Z1485 93),(R (R Z5748 u62 62) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6674,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3765,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1027 84),Z5002,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1765,Z6134,Z1765,Z1765⟩,⟨(R u113 Z2617 113),(R (R Z7410 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z292,Z4094,Z292,Z292⟩,⟨Z1200,(R (R Z5245 u62 62) u126 126),Z1200,Z1200⟩,⟨(R u104 (R u103 Z2012 103) 104),(R (R Z6313 u16 16) u80 80),(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,Z2868⟩,⟨⟨Z501,(R (R Z4415 u62 62) u126 126),Z501,Z501⟩,⟨Z1381,Z5555,Z1381,Z1381⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6486,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,(R u63 (R Z3232 u61 61) 63)⟩,⟨⟨(R Z694 u16 16),(R Z4769 u8 8),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1501 29),Z5960,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2491 49),Z6770,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3505⟩⟩,⟨⟨⟨Z139,Z3830,Z139,Z139⟩,⟨(R u29 Z1044 29),Z5058,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1840 u40 40) u44 44),Z6182,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u84 Z2673 84),(R (R Z7438 u16 16) u80 80),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z332,(R (R Z4182 u62 62) u126 126),Z332,Z332⟩,⟨Z1237,Z5418,Z1237,Z1237⟩,⟨(R u104 Z2071 104),Z6352,(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R Z2916 u61 61)⟩,⟨⟨Z525,Z4492,Z525,Z525⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z5623 u62 62) u126 126),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2314 109),Z6536,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3319⟩,⟨⟨Z776,(R Z4816 u8 8),Z776,Z776⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5996,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2514 113),Z6877,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3595,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4831 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6014,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2519 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3848,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u93 Z1083 93),Z5069,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z6196,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u113 Z2713 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z340,Z4206,Z340,Z340⟩,⟨Z1242,Z5427,Z1242,Z1242⟩,⟨(R u45 Z2084 45),Z6362,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2942⟩,⟨⟨Z542,Z4528,Z542,Z542⟩,⟨Z1442,Z5653,Z1442,Z1442⟩,⟨(R u109 Z2320 109),Z6554,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3645,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z929,(R (R (R Z4896 u8 8) u62 62) u126 126),Z929,Z929⟩,⟨(R Z1653 u80 80),Z6054,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2553 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3974 u8 8),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1139,Z5129,Z1139,Z1139⟩,⟨(R u45 Z1880 45),Z6246,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2783,(R (R Z7482 u16 16) u80 80),Z2783,Z2783⟩⟩,⟨⟨(R u1 Z408 1),Z4326,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1307,(R (R Z5462 u62 62) u126 126),Z1307,Z1307⟩,⟨(R u108 Z2176 108),Z6412,(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R u124 Z3029 124)⟩,⟨⟨Z562,(R (R Z4616 u62 62) u126 126),Z562,Z562⟩,⟨(R u124 Z1458 124),Z5713,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2359 109),Z6594,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3737,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1016 84),Z4972,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1729,Z6108,Z1729,Z1729⟩,⟨(R u49 Z2590 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z277,(R (R (R Z4043 u8 8) u62 62) u126 126),Z277,Z277⟩,⟨Z1172,(R (R Z5185 u62 62) u126 126),Z1172,Z1172⟩,⟨(R u104 Z1965 104),(R (R Z6296 u16 16) u80 80),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2840,Z7762,Z2840,Z2840⟩⟩,⟨⟨Z483,Z4383,Z483,Z483⟩,⟨Z1357,Z5521,Z1357,Z1357⟩,⟨(R u108 Z2224 108),Z6456,(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u124 Z3091 124)⟩,⟨⟨(R u108 Z611 108),(R Z4751 u8 8),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u93 Z1490 93),(R (R Z5805 u62 62) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2435,Z6688,Z2435,Z2435⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3797,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1032 84),Z5014,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u103 Z1796 103),Z6154,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2651 u20 20),(R (R Z7423 u16 16) u80 80),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z297,Z4123,Z297,Z297⟩,⟨Z1216,Z5259,Z1216,Z1216⟩,⟨(R u104 (R u103 Z2058 103) 104),(R (R Z6330 u16 16) u80 80),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,Z2877⟩,⟨⟨Z506,Z4428,Z506,Z506⟩,⟨Z1407,(R (R Z5579 u62 62) u126 126),Z1407,Z1407⟩,⟨(R u124 (R u108 Z2284 108) 124),Z6498,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,Z3264⟩,⟨⟨(R Z720 u80 80),(R Z4799 u8 8),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1508 29),(R (R Z5972 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2497 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z883,(R Z4842 u8 8),Z883,Z883⟩,⟨(R u93 Z1590 93),Z6022,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2524 49),(R (R Z7070 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3861,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1098,Z5093,Z1098,Z1098⟩,⟨(R u108 Z1853 108),Z6214,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2750,(R (R Z7451 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨(R u103 Z346 103),Z4228,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u84 Z1246 84),Z5436,(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨(R u109 Z2122 109),Z6378,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z2970 u60 60)⟩,⟨⟨Z546,(R (R Z4547 u62 62) u126 126),Z546,Z546⟩,⟨(R u124 Z1446 124),Z5659,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2324 109),Z6562,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3668,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z958 u20 20),Z4917,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1657 u80 80),Z6066,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2557 113),Z7264,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z244,(R Z3990 u8 8),Z244,Z244⟩,⟨Z1144,Z5139,Z1144,Z1144⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6256,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2787,(R (R Z7488 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z455,Z4336,Z455,Z455⟩,⟨Z1322,Z5477,Z1322,Z1322⟩,⟨Z2182,Z6428,Z2182,Z2182⟩,(R Z3051 u127 127)⟩,⟨⟨Z567,(R (R Z4686 u62 62) u126 126),Z567,Z567⟩,⟨(R u29 Z1471 29),(R (R Z5723 u62 62) u126 126),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2382,Z6654,Z2382,Z2382⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3758,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1020 84),Z4981,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1737,Z6118,Z1737,Z1737⟩,⟨(R u113 Z2604 113),Z7332,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z284,Z4065,Z284,Z284⟩,⟨Z1186,Z5218,Z1186,Z1186⟩,⟨(R u104 (R u103 Z2004 103) 104),(R (R Z6302 u16 16) u80 80),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,Z2847⟩,⟨⟨Z491,Z4387,Z491,Z491⟩,⟨Z1364,(R (R Z5530 u62 62) u126 126),Z1364,Z1364⟩,⟨Z2235,Z6472,Z2235,Z2235⟩,(R u124 Z3096 124)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4756 u8 8),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1494 93),(R (R Z5845 u62 62) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2459 u16 16) u40 40),Z6698,(R (R Z2459 u16 16) u40 40),(R (R Z2459 u16 16) u40 40)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3813,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1036 84),Z5023,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1815,Z6164,Z1815,Z1815⟩,⟨(R u124 Z2659 124),(R (R Z7429 u16 16) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z314,Z4138,Z314,Z314⟩,⟨Z1230,Z5278,Z1230,Z1230⟩,⟨(R u104 (R u103 Z2062 103) 104),(R (R Z6340 u16 16) u80 80),(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,(R u104 Z2882 104)⟩,⟨⟨Z510,(R (R Z4463 u62 62) u126 126),Z510,Z510⟩,⟨Z1411,(R (R Z5596 u62 62) u126 126),Z1411,Z1411⟩,⟨(R u108 Z2290 108),Z6518,(R u108 Z2290 108),(R u108 Z2290 108)⟩,Z3284⟩,⟨⟨(R Z747 u16 16),(R Z4804 u8 8),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1531 93),Z5980,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2507 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z907 u20 20),(R Z4852 u8 8),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1624,Z6034,Z1624,Z1624⟩,⟨(R u49 Z2529 49),(R (R Z7188 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3880,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1111,Z5103,Z1111,Z1111⟩,⟨(R u104 Z1857 104),Z6222,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2758 u62 62),(R (R Z7457 u16 16) u80 80),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4248 u62 62) u126 126),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u29 Z1255 29),Z5445,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2157 u44 44),Z6386,(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u124 Z2988 124)⟩,⟨⟨Z554,Z4576,Z554,Z554⟩,⟨(R u84 Z1450 84),Z5673,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2329,Z6578,Z2329,Z2329⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z968 84),(R (R Z4935 u62 62) u126 126),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6084,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2576 49),(R (R Z7295 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z264,(R Z4006 u8 8),Z264,Z264⟩,⟨Z1148,Z5153,Z1148,Z1148⟩,⟨Z1943,Z6272,Z1943,Z1943⟩,⟨(R u103 Z2816 103),Z7577,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z466,(R (R Z4362 u62 62) u126 126),Z466,Z466⟩,⟨Z1345,(R (R Z5492 u62 62) u126 126),Z1345,Z1345⟩,⟨(R Z2210 u44 44),Z6436,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u124 Z3082 124)⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z4704 u62 62) u126 126),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u29 Z1477 29),Z5739,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6662,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3762,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1024 84),Z4992,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1761,Z6128,Z1761,Z1761⟩,⟨(R u113 Z2614 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z289,Z4077,Z289,Z289⟩,⟨Z1197,Z5235,Z1197,Z1197⟩,⟨(R u104 (R u103 Z2009 103) 104),(R (R Z6309 u16 16) u80 80),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,Z2858⟩,⟨⟨Z497,Z4408,Z497,Z497⟩,⟨Z1375,(R (R Z5540 u62 62) u126 126),Z1375,Z1375⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6480,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4762 u8 8),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1498 93),(R (R Z5864 u62 62) u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u108 (R u104 Z2472 104) 108),(R (R Z6749 u16 16) u80 80),(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3824,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1040 84),(R (R Z5045 u62 62) u126 126),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1828,(R (R Z6176 u16 16) u80 80),Z1828,Z1828⟩,⟨(R u124 (R u84 Z2669 84) 124),(R (R Z7433 u16 16) u80 80),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z329,Z4148,Z329,Z329⟩,⟨(R u84 Z1234 84),(R (R Z5301 u62 62) u126 126),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u104 (R u103 Z2066 103) 104),(R (R Z6346 u16 16) u80 80),(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,Z2888⟩,⟨⟨Z519,Z4472,Z519,Z519⟩,⟨Z1416,(R (R Z5606 u62 62) u126 126),Z1416,Z1416⟩,⟨(R u45 Z2305 45),Z6528,(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R (R Z3314 u126 126) u127 127)⟩,⟨⟨(R Z772 u80 80),(R (R (R Z4811 u8 8) u62 62) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1554 29),Z5990,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2511 113),Z6809,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3639,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z923 84),(R (R (R Z4874 u8 8) u62 62) u126 126),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1630 u16 16),(R (R Z6044 u16 16) u80 80),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2549 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z189,Z3884,Z189,Z189⟩,⟨Z1128,Z5111,Z1128,Z1128⟩,⟨(R u108 (R u104 Z1861 104) 108),(R (R Z6236 u16 16) u80 80),(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨Z2773,(R (R Z7475 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨(R u104 Z392 104),Z4316,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u93 Z1287 93),Z5454,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 Z2166 108),Z6402,(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u63 Z3016 63)⟩,⟨⟨Z558,Z4602,Z558,Z558⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R Z5691 u62 62) u126 126),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u45 Z2334 45),Z6586,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3722,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z972 84),Z4959,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6094,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2586 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z268 u8 8),(R Z4016 u8 8),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1160,Z5172,Z1160,Z1160⟩,⟨(R u104 Z1954 104),Z6284,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u103 Z2823 103),Z7687,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z476,Z4377,Z476,Z476⟩,⟨Z1353,Z5512,Z1353,Z1353⟩,⟨(R u108 Z2217 108),Z6448,(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u124 (R u108 Z3086 108) 124)⟩,⟨⟨(R u108 Z600 108),(R Z4733 u8 8),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u93 Z1486 93),Z5757,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2412 109),Z6676,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3773,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1028 84),Z5003,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1774,Z6136,Z1774,Z1774⟩,⟨Z2626,(R (R Z7411 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z293,Z4106,Z293,Z293⟩,⟨Z1201,Z5247,Z1201,Z1201⟩,⟨(R u104 (R u103 Z2013 103) 104),(R (R Z6314 u16 16) u80 80),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,(R u104 Z2869 104)⟩,⟨⟨Z502,(R (R Z4416 u62 62) u126 126),Z502,Z502⟩,⟨Z1383,(R (R Z5557 u62 62) u126 126),Z1383,Z1383⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6488,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,(R u63 (R Z3233 u61 61) 63)⟩,⟨⟨(R Z695 u16 16),(R Z4770 u8 8),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1502 29),Z5962,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2492 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3506⟩⟩,⟨⟨⟨Z141,Z3841,Z141,Z141⟩,⟨(R u93 Z1070 93),Z5060,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u104 Z1845 104),Z6184,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u124 (R u84 Z2674 84) 124),(R (R Z7439 u16 16) u80 80),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4183 u62 62) u126 126),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u84 Z1238 84),Z5421,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u104 Z2072 104),Z6354,(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R u113 Z2921 113)⟩,⟨⟨Z531,(R (R Z4506 u62 62) u126 126),Z531,Z531⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z5636 u62 62) u126 126),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2315 109),Z6546,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3320⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4817 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1565 29),Z6006,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2515 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3596,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4836 u8 8) u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1580 93),Z6016,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2521 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3849,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u93 Z1088 93),(R (R Z5071 u62 62) u126 126),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u104 Z1850 104),Z6198,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2731,(R (R Z7447 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R u103 Z341 103),Z4208,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1243,(R (R Z5429 u62 62) u126 126),Z1243,Z1243⟩,⟨(R u109 Z2110 109),Z6364,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2946⟩,⟨⟨Z543,Z4538,Z543,Z543⟩,⟨(R u124 Z1443 124),Z5654,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2321 109),Z6556,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3328⟩⟩,⟨⟨⟨Z35,Z3649,Z35,Z35⟩,⟨Z934,(R (R (R Z4899 u8 8) u62 62) u126 126),Z934,Z934⟩,⟨Z1654,Z6056,Z1654,Z1654⟩,⟨(R u113 Z2554 113),(R (R Z7201 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z3976 u8 8),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1140,Z5131,Z1140,Z1140⟩,⟨(R Z1894 u39 39),Z6248,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R Z2784 u126 126),(R (R Z7484 u16 16) u80 80),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u65 Z434 65),Z4328,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1309,Z5464,Z1309,Z1309⟩,⟨(R u108 Z2177 108),Z6414,(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u124 Z3033 124)⟩,⟨⟨Z563,(R (R Z4666 u62 62) u126 126),Z563,Z563⟩,⟨(R u124 (R u84 Z1459 84) 124),(R (R Z5715 u62 62) u126 126),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2360 109),Z6596,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3739,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1017 84),(R (R Z4977 u62 62) u126 126),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1730,(R (R Z6110 u16 16) u80 80),Z1730,Z1730⟩,⟨(R u49 Z2591 49),(R (R Z7306 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z281,(R (R (R Z4044 u8 8) u62 62) u126 126),Z281,Z281⟩,⟨Z1175,(R (R Z5188 u62 62) u126 126),Z1175,Z1175⟩,⟨(R u104 Z1966 104),(R (R Z6298 u16 16) u80 80),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2841,Z7790,Z2841,Z2841⟩⟩,⟨⟨Z486,Z4384,Z486,Z486⟩,⟨Z1358,Z5522,Z1358,Z1358⟩,⟨(R u108 Z2225 108),Z6458,(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u124 (R u108 Z3092 108) 124)⟩,⟨⟨(R Z612 u80 80),(R Z4753 u8 8),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1491 93),(R (R Z5809 u62 62) u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2456 u40 40) u44 44),Z6690,(R (R Z2456 u40 40) u44 44),(R (R Z2456 u40 40) u44 44)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3799,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1033 84),Z5015,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u103 Z1808 103),Z6156,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z7424 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z298,Z4130,Z298,Z298⟩,⟨(R (R Z1224 u8 8) u20 20),Z5262,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u104 (R u103 Z2059 103) 104),(R (R Z6332 u16 16) u80 80),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,(R u104 Z2878 104)⟩,⟨⟨Z507,Z4432,Z507,Z507⟩,⟨Z1408,(R (R Z5582 u62 62) u126 126),Z1408,Z1408⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6500,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,(R u63 Z3272 63)⟩,⟨⟨(R Z721 u80 80),(R Z4801 u8 8),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1527 93),Z5974,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2502 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3617,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z904 u20 20),(R (R (R Z4847 u8 8) u62 62) u126 126),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1591 93),Z6024,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2525 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z178,Z3866,Z178,Z178⟩,⟨Z1102,Z5096,Z1102,Z1102⟩,⟨Z1854,Z6216,Z1854,Z1854⟩,⟨(R Z2755 u62 62),(R (R Z7452 u16 16) u80 80),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z347,Z4232,Z347,Z347⟩,⟨Z1247,Z5439,Z1247,Z1247⟩,⟨Z2133,Z6380,Z2133,Z2133⟩,(R (R Z2972 u60 60) u62 62)⟩,⟨⟨Z548,(R (R Z4548 u62 62) u126 126),Z548,Z548⟩,⟨(R u84 Z1447 84),(R (R Z5661 u62 62) u126 126),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2325 109),Z6564,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3675,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z959 u20 20),(R (R Z4919 u62 62) u126 126),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1658 u80 80),Z6078,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2558 113),Z7282,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z247,(R Z3992 u8 8),Z247,Z247⟩,⟨Z1145,Z5141,Z1145,Z1145⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6258,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u63 Z2796 63),Z7511,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z459,Z4354,Z459,Z459⟩,⟨Z1323,(R (R Z5479 u62 62) u126 126),Z1323,Z1323⟩,⟨Z2187,Z6430,Z2187,Z2187⟩,(R u124 Z3079 124)⟩,⟨⟨Z568,(R (R Z4687 u62 62) u126 126),Z568,Z568⟩,⟨(R u29 Z1473 29),Z5732,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2383 45),Z6656,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3759,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1021 84),Z4985,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1756,Z6120,Z1756,Z1756⟩,⟨(R u113 Z2605 113),Z7341,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z285,Z4068,Z285,Z285⟩,⟨Z1193,(R (R Z5220 u62 62) u126 126),Z1193,Z1193⟩,⟨(R u104 (R u103 Z2006 103) 104),(R (R Z6304 u16 16) u80 80),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,Z2849⟩,⟨⟨Z492,Z4388,Z492,Z492⟩,⟨Z1368,Z5532,Z1368,Z1368⟩,⟨Z2241,Z6474,Z2241,Z2241⟩,(R u124 (R u108 Z3097 108) 124)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4757 u8 8),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1495 93),(R (R Z5848 u62 62) u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u44 44),Z6700,(R (R (R Z2460 u16 16) u40 40) u44 44),(R (R (R Z2460 u16 16) u40 40) u44 44)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3816,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1037 84),Z5025,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1818,Z6170,Z1818,Z1818⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R Z7430 u16 16) u80 80),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R Z321 u8 8),Z4140,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1231,Z5279,Z1231,Z1231⟩,⟨(R u104 (R u103 Z2063 103) 104),(R (R Z6341 u16 16) u80 80),(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,(R u104 Z2883 104)⟩,⟨⟨Z511,(R (R Z4464 u62 62) u126 126),Z511,Z511⟩,⟨Z1412,Z5599,Z1412,Z1412⟩,⟨(R u45 Z2297 45),Z6520,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u124 Z3308 124)⟩,⟨⟨(R Z748 u16 16),(R Z4806 u8 8),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1532 93),Z5982,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2508 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z920 84),(R Z4855 u8 8),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1627 u16 16),Z6036,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2530 49),(R (R Z7190 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3881,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1114,Z5106,Z1114,Z1114⟩,⟨(R u108 Z1858 108),Z6224,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2760 u62 62),(R (R Z7459 u16 16) u80 80),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R u104 Z386 104),Z4313,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1278,Z5447,Z1278,Z1278⟩,⟨(R Z2158 u44 44),Z6390,(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R Z2997 u126 126)⟩,⟨⟨Z555,(R (R Z4582 u62 62) u126 126),Z555,Z555⟩,⟨Z1451,Z5674,Z1451,Z1451⟩,⟨(R u45 Z2330 45),Z6580,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3716,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z969 84),Z4954,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6086,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2577 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z265,(R Z4008 u8 8),Z265,Z265⟩,⟨Z1154,(R (R Z5155 u62 62) u126 126),Z1154,Z1154⟩,⟨(R Z1947 u40 40),Z6276,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2817,Z7641,Z2817,Z2817⟩⟩,⟨⟨Z471,(R (R Z4363 u62 62) u126 126),Z471,Z471⟩,⟨Z1347,(R (R Z5497 u62 62) u126 126),Z1347,Z1347⟩,⟨(R Z2211 u44 44),Z6440,(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u124 Z3083 124)⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z4714 u62 62) u126 126),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5741 u62 62) u126 126),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2395 45),Z6666,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1025 84),Z4998,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1762,Z6130,Z1762,Z1762⟩,⟨(R u113 Z2615 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z290,Z4078,Z290,Z290⟩,⟨Z1198,Z5238,Z1198,Z1198⟩,⟨(R u104 (R u103 Z2010 103) 104),(R (R Z6310 u16 16) u80 80),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,(R Z2864 u40 40)⟩,⟨⟨Z498,(R (R Z4413 u62 62) u126 126),Z498,Z498⟩,⟨Z1376,Z5547,Z1376,Z1376⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6482,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z671,(R Z4764 u8 8),Z671,Z671⟩,⟨(R u93 Z1499 93),Z5954,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u108 (R u104 Z2478 104) 108),(R (R Z6764 u16 16) u80 80),(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3825,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1041 84),(R (R Z5049 u62 62) u126 126),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1834,Z6178,Z1834,Z1834⟩,⟨(R u124 Z2671 124),(R (R Z7434 u16 16) u80 80),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u103 Z330 103),Z4162,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1235,(R (R Z5305 u62 62) u126 126),Z1235,Z1235⟩,⟨(R u104 Z2068 104),(R (R Z6348 u16 16) u80 80),(R u104 Z2068 104),(R u104 Z2068 104)⟩,Z2893⟩,⟨⟨Z522,Z4476,Z522,Z522⟩,⟨Z1419,Z5613,Z1419,Z1419⟩,⟨(R (R u45 Z2312 45) u61 61),Z6530,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3317⟩,⟨⟨(R Z773 u80 80),(R Z4814 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1555 29),Z5992,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2512 113),Z6842,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3641,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z924 84),(R Z4885 u8 8),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1631 u16 16),Z6046,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2550 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z194,Z3885,Z194,Z194⟩,⟨Z1133,(R (R Z5113 u62 62) u126 126),Z1133,Z1133⟩,⟨(R u108 (R u104 Z1862 104) 108),Z6238,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨Z2776,(R (R Z7477 u16 16) u80 80),Z2776,Z2776⟩⟩,⟨⟨(R u104 Z395 104),Z4318,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R u93 Z1292 93),Z5457,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2170,Z6404,Z2170,Z2170⟩,(R u63 Z3018 63)⟩,⟨⟨Z559,Z4604,Z559,Z559⟩,⟨(R u124 Z1455 124),(R (R Z5696 u62 62) u126 126),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2336 45),Z6588,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3724,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z979,Z4962,Z979,Z979⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6098,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2587 49),(R (R Z7302 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4034 u8 8),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1165,(R (R Z5176 u62 62) u126 126),Z1165,Z1165⟩,⟨(R u104 Z1961 104),Z6288,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u103 Z2829 103),Z7688,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z477,Z4378,Z477,Z477⟩,⟨Z1354,Z5514,Z1354,Z1354⟩,⟨(R u108 Z2219 108),Z6450,(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u124 (R u108 Z3088 108) 124)⟩,⟨⟨(R u108 Z601 108),(R Z4738 u8 8),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u93 Z1487 93),(R (R Z5772 u62 62) u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6678,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3793,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1029 84),Z5005,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1788 u39 39),Z6146,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2628,(R (R Z7419 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z294,(R (R Z4114 u62 62) u126 126),Z294,Z294⟩,⟨Z1203,Z5249,Z1203,Z1203⟩,⟨(R u103 Z2022 103),(R (R Z6316 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u104 Z2872 104)⟩,⟨⟨Z503,Z4422,Z503,Z503⟩,⟨Z1386,Z5566,Z1386,Z1386⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6492,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,(R u63 (R Z3234 u61 61) 63)⟩,⟨⟨Z696,(R Z4773 u8 8),Z696,Z696⟩,⟨(R u29 Z1503 29),Z5964,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2493 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3527⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3842,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u93 Z1076 93),Z5061,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u108 Z1846 108),Z6186,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2682 49),(R (R Z7440 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z334,(R (R Z4184 u62 62) u126 126),Z334,Z334⟩,⟨(R u84 Z1239 84),Z5422,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u104 Z2075 104),Z6356,(R u104 Z2075 104),(R u104 Z2075 104)⟩,(R u113 Z2927 113)⟩,⟨⟨Z536,(R (R Z4507 u62 62) u126 126),Z536,Z536⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5641 u62 62) u126 126),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2316 109),Z6548,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3321⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4819 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6008,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2516 113),Z6912,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3586⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30184 ok30184)
